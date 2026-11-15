#!/usr/bin/env python3
"""Reader copies of blueprint chapters for Phase 45's cold reads.

Strips what a reader of the rendered blueprint does not see as text: the
`\\lean{...}` pins, `\\leanok` and `\\uses{...}` (which may span lines).
Labels and `\\cref`s stay, since the rendered text shows them as numbers
and a cold reader needs to say where a reference points.

Usage: python3 notes/pencil-read/reader_copy.py OUTDIR CHAPTER.tex [...]
"""
import pathlib
import re
import sys


def strip(src: str) -> str:
    src = re.sub(r"^[ \t]*\\(?:lean|uses)\{[^}]*\}[ \t]*\n", "", src, flags=re.M | re.S)
    src = re.sub(r"^[ \t]*\\leanok[ \t]*\n", "", src, flags=re.M)
    return src


def main() -> None:
    out = pathlib.Path(sys.argv[1])
    out.mkdir(parents=True, exist_ok=True)
    for name in sys.argv[2:]:
        p = pathlib.Path(name)
        text = strip(p.read_text())
        assert "\\lean{" not in text and "\\uses{" not in text, name
        (out / p.name).write_text(text)
        print(p.name, len(text.splitlines()), "lines")


if __name__ == "__main__":
    main()
