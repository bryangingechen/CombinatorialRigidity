#!/usr/bin/env bash
#
# scripts/cloud-setup.sh — provision a Claude Code cloud VM for this repository.
#
#   bash scripts/cloud-setup.sh              Lean only: elan, the pinned toolchain, the dependencies
#                                            at the manifest's pins, Mathlib's prebuilt files
#   bash scripts/cloud-setup.sh --blueprint  that, and TeX, graphviz and blueprint/.venv, which
#                                            blueprint/verify.sh needs
#
# Idempotent, and never `lake update`. It does not build the project: `Matroid` and this
# library have no prebuilt files, so the first `lake build` compiles both (CLOUD.md, *What a
# session costs*). One log per step is in /tmp/cloud-setup/. Exits 1 if a step failed.
#
# Hosts beyond GitHub and the default package managers: release.lean-lang.org and
# releases.lean-lang.org (the toolchain), cache.mathlib.org (Mathlib's prebuilt files).

if [ "${CLAUDE_CODE_REMOTE:-}" != true ]; then
  echo "cloud-setup: this is not a cloud session (CLAUDE_CODE_REMOTE is unset); nothing done." >&2
  exit 1
fi

cd "$(dirname "${BASH_SOURCE[0]}")/.." || exit 1
R=/tmp/cloud-setup; mkdir -p "$R"; : > "$R/status"
export PATH="$HOME/.elan/bin:$PATH"

step() {   # step NAME COMMAND...: run it, log it, record "ok" or "FAILED" with the time
  local name=$1 t=$SECONDS; shift
  if "$@" > "$R/$name.log" 2>&1; then echo "$name ok $((SECONDS - t))s" >> "$R/status"
  else echo "$name FAILED $((SECONDS - t))s: $R/$name.log" >> "$R/status"; return 1; fi
}

install_elan() {
  command -v elan > /dev/null || {
    curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
      -o "$R/elan-init.sh" && sh "$R/elan-init.sh" -y --default-toolchain none
  } || return 1
  # So that every later shell finds lake without a PATH line.
  ln -sf "$HOME"/.elan/bin/* /usr/local/bin/
}
install_tex() {
  export DEBIAN_FRONTEND=noninteractive
  apt-get update -q && apt-get install -y -q --no-install-recommends \
    texlive-xetex texlive-latex-recommended texlive-latex-extra texlive-pictures \
    texlive-science texlive-lang-english texlive-bibtex-extra lmodern fonts-lmodern latexmk \
    graphviz libgraphviz-dev pkg-config gcc python3-dev python3-venv
}
install_venv() {
  [ -x blueprint/.venv/bin/leanblueprint ] && return 0
  python3 -m venv blueprint/.venv && blueprint/.venv/bin/pip install -q pygraphviz &&
    blueprint/.venv/bin/pip install -q -r blueprint/requirements.txt
}

# A process that loads the whole library maps more files than the kernel's default allows.
sysctl -qw vm.max_map_count=1048576 2> /dev/null

( step elan install_elan && step toolchain lake --version && step mathlib-cache lake exe cache get ) &
[ "${1:-}" = --blueprint ] && ( step tex install_tex && step venv install_venv ) &
wait

cat "$R/status"
! grep -q FAILED "$R/status"
