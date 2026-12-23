#!/usr/bin/env bash
#
# scripts/cloud-wait.sh — wait until a cloud worker has pushed. Git calls only, so it costs the
# coordinator's machine nothing. Run it in the background (CLOUD.md, *The loop*).
#
#   scripts/cloud-wait.sh BRANCH SHA MINUTES
#
# CLOUD_URL, if set, is the repository to watch in place of origin (a private one).
# Exit 0: origin's BRANCH is no longer at SHA (the new sha is printed).
# Exit 2: the time is up and BRANCH has not moved. The worker may still run, may have returned
#         BLOCKED, or may have died: read its run (RemoteTrigger list_runs, get_run_log).
[ $# = 3 ] || { sed -n '3,13p' "$0"; exit 1; }
cd "$(dirname "${BASH_SOURCE[0]}")/.." || exit 1
url=${CLOUD_URL:-$(git remote get-url origin | sed 's#^git@github.com:#https://github.com/#')}
old=$(git rev-parse --verify -q "$2^{commit}") || { echo "cloud-wait: no commit $2 here" >&2; exit 1; }
end=$((SECONDS + 60 * $3))
while :; do
  new=$(git ls-remote "$url" "refs/heads/$1" 2> /dev/null | cut -f1)
  [ -n "$new" ] && [ "$new" != "$old" ] && { echo "cloud-wait: $1 moved to $new"; exit 0; }
  [ $SECONDS -ge $end ] && { echo "cloud-wait: $3 min are up; $1 is at ${new:-nothing}"; exit 2; }
  sleep 60
done
