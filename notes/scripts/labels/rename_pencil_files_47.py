#!/usr/bin/env python3
"""Phase 47 item 8: the names of the Lean files in `Pencil/Lifted/` and `Pencil/EveryDimension/`.

Run from the repo root:
  python3 notes/scripts/labels/rename_pencil_files_47.py          report only
  python3 notes/scripts/labels/rename_pencil_files_47.py --write  move the files and rewrite their names

RENAMES is explicit, old to new, by directory.  A name with its directory (`Lifted/Cut.lean`,
`….Lifted.Cut`) is rewritten in the files that the label script of 45b follows and in the two live notes of NOTES.
A name without its directory is ambiguous, so BARE lists each such place by hand, as a file, the old
text and the new.  In a Lean file a comment line that becomes longer than 100 characters is wrapped.
Closed notes keep the old names.  No declaration is renamed.
"""
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rename_pencil_labels import FOLLOW, git  # noqa: E402
from rename_pencil_labels_45d import wrap  # noqa: E402

PENCIL = "CombinatorialRigidity/Molecular/Molecule/Pencil/"
RENAMES = {
    "Lifted": """
Bridge LiftingSpaceDimension
Carrier LiftingSpace
Configuration LiftedPicture
ContractCurve ContractionCurve
Coverage Steps
CoverageChain Chains
CoverageCut SmallerGraphs
CoverageTheoremS AdditiveSet
Cut SubgraphsAndPaths
Ear ChainRank
Flat LiftingPlanes
GenericBase DistinctPanels
GoodEar DegreeTwoBody
Lines Tetrahedron
Orbit ShortChains
Statements RealizationTheorem
""",
    "EveryDimension": """
Arms ReductionCases
Carrier LiftedPicture
Chain LongChain
Chains ChainEdgeCount
Collineation LinearMapsOfNormals
ConditionLinear SpanOfClosedNbhd
Configuration LiftedRealization
Contract ContractionRank
ContractAdditive Contraction
Coverage LiftedRank
Cut CutVertexAndBridges
EarData ChainPlacements
EarFree TrivialLifts
Flat FlatPicture
Generic NondegenerateRank
GluedEnds RelativeScrews
GoodEar DegreeTwoBody
Short ChainStep
ShortThree ThreeInteriorBodies
StarsThree StarsThreeBodies
TheoremS AdditiveSet
Witness OneLiftedPicture
""",
}
RENAMES = {d: dict(l.split() for l in t.strip().split("\n")) for d, t in RENAMES.items()}
NOTES = {"notes/Phase47.md", "notes/pencil-read/unread-by-the-pi.md"}

# Names without their directory, by the file's path before the move: (file, old text, new text).
BARE = [
    ("CombinatorialRigidity/Mathlib/Data/Set/Card.lean",
     "or of a chain of bridges in `Molecular/Molecule/Pencil/Lifted/` (`Cut.lean`,\n  `Ear.lean`, `Orbit.lean`).",
     "or of a path of bridges in `Molecular/Molecule/Pencil/`."),
    ("CombinatorialRigidity/Mathlib/LinearAlgebra/Matrix/NonsingularInverse.lean",
     "`Carrier.lean`, `exists_det_poly` in `GenericBase.lean`, and `Configuration.lean`)",
     "`LiftingSpace.lean`, `exists_det_poly` in `DistinctPanels.lean`, and `LiftedPicture.lean`)"),
    (PENCIL + "EveryDimension/ContractAdditive.lean", "before `Bridge`.", "before that file."),
    (PENCIL + "Lifted/Carrier.lean", "(those are in `Configuration.lean`)", "(those are in `LiftedPicture.lean`)"),
    (PENCIL + "Lifted/Carrier.lean", "\n`Configuration.lean`). -/", "\n`LiftedPicture.lean`). -/"),
    (PENCIL + "Lifted/Configuration.lean", "definitions of `Carrier.lean`", "definitions of `LiftingSpace.lean`"),
    (PENCIL + "Lifted/Ear.lean", "\n`Cut.lean`: its interior", "\n`SubgraphsAndPaths.lean`: its interior"),
    ("DESIGN.md", "\n  (`Carrier.lean`): a nonzero", "\n  (`Lifted/LiftingSpace.lean`): a nonzero"),
    ("DESIGN.md", "`contractPicturePoly`, `ContractCurve.lean`", "`contractPicturePoly`, `ContractionCurve.lean`"),
    ("DESIGN.md", "`exists_incidence` (`Orbit.lean`)", "`exists_incidence` (`ShortChains.lean`)"),
    ("TACTICS-GOLF.md", "`Lifted/{Contract,ContractAdditive,ContractCurve,Configuration,CoverageCut}.lean`",
     "`Lifted/{ContractionCurve,LiftedPicture,SmallerGraphs}.lean`"),
    ("TACTICS-GOLF.md", "B6b, `Flat.lean` 544", "B6b, `Lifted/LiftingPlanes.lean`"),
    ("TACTICS-GOLF.md", "B6c, `Ear.lean`'s", "B6c, `Lifted/ChainRank.lean`'s"),
    ("notes/FRICTION.md", "is outside `GluedEnds.lean`'s", "is outside `RelativeScrews.lean`'s"),
    ("notes/FRICTION.md", "in `GluedEnds.lean`'s closure", "in `RelativeScrews.lean`'s closure"),
    ("notes/FRICTION.md", "(`Lifted/Carrier.lean`, `Ear.lean`)", "(`Lifted/Carrier.lean`, `ChainRank.lean`)"),
    ("notes/FRICTION.md", "`Graph.HasLiftedRank.of_openEar_of_cert` (`Ear.lean`)",
     "`Graph.HasLiftedRank.of_openEar_of_cert` (`ChainRank.lean`)"),
    ("notes/FRICTION.md", "`Graph.HasLiftedRank.of_openEar_two_of_splitOff` (`Orbit.lean`)",
     "`Graph.HasLiftedRank.of_openEar_two_of_splitOff` (`ShortChains.lean`)"),
    ("notes/FRICTION.md", "mem_liftingSpace_of_coplanar` (`Configuration.lean`)",
     "mem_liftingSpace_of_coplanar` (`LiftedPicture.lean`)"),
    ("notes/FRICTION.md", "`Graph.finrank_liftingPlanes` (`Flat.lean`)",
     "`Graph.finrank_liftingPlanes` (`LiftingPlanes.lean`)"),
    ("notes/FRICTION.md", "\n  (`ContractCurve.lean`), since deleted", "\n  (`ContractionCurve.lean`), since deleted"),
    ("notes/FRICTION.md", "`eq_zero_of_dotProduct_triple` (`GenericBase.lean`,",
     "`eq_zero_of_dotProduct_triple` (`DistinctPanels.lean`,"),
]


def main():
    write = "--write" in sys.argv
    for d, t in RENAMES.items():
        have = {f[:-5] for f in os.listdir(PENCIL + d) if f.endswith(".lean")}
        assert len(set(t.values())) == len(t), f"{d}: a new name twice"
        assert set(t) <= have, f"{d}: no such file: {set(t) - have}"
        assert not set(t.values()) & have, f"{d}: taken: {set(t.values()) & have}"
    pat = re.compile(r"(?<![A-Za-z])(Lifted|EveryDimension)([/.])([A-Z][A-Za-z]*)(?![A-Za-z])")
    total = files = wrapped = 0
    for path in git("ls-files").split("\n"):
        if not path or not (FOLLOW.search(path) or path in NOTES):
            continue
        try:
            text = open(path, encoding="utf-8").read()
        except (OSError, UnicodeDecodeError):
            continue
        n, lines, changed = 0, None, set()
        for f, old, new in BARE:
            if f == path:
                assert text.count(old) == 1, (path, text.count(old), old)
                text, n = text.replace(old, new), n + 1
        lines = text.split("\n")
        for i, l in enumerate(lines):
            lines[i] = pat.sub(lambda m: m[1] + m[2] + RENAMES[m[1]].get(m[3], m[3]), l)
            if lines[i] != l:
                n, changed = n + 1, changed | {i}
        if path.endswith(".lean"):
            lines, k = wrap(lines, changed | {i for i, l in enumerate(lines) if len(l) > 100 and "http" not in l and n})
            wrapped += k
        if n:
            total, files = total + n, files + 1
            if write:
                open(path, "w", encoding="utf-8").write("\n".join(lines))
    if write:
        for d, t in RENAMES.items():
            for old, new in t.items():
                git("mv", f"{PENCIL}{d}/{old}.lean", f"{PENCIL}{d}/{new}.lean")
    print(f"{sum(map(len, RENAMES.values()))} files renamed; {total} lines changed in {files} files; "
          f"line breaks moved in Lean comments: {wrapped} ({'written' if write else 'report only'})")


if __name__ == "__main__":
    main()
