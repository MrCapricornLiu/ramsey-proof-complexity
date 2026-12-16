"""Check the name, kind, and axiom tables of the resilience proof export."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "verification"))
from exports import check, parse, decode, expect_fail  # noqa: E402

decls = parse(Path(sys.argv[1]))
targets = {decode("BinaryRamsey.Paper." + name): kind for name, kind in (
    ("ResilienceGoal", "def"), ("afterEdits", "def"), ("resilience", "thm"),
    ("edited_tests", "thm"))}
check(decls, targets)
for key in targets:
    bad = dict(decls)
    del bad[key]
    expect_fail(bad, targets, "missing or different kind")
expect_fail({**decls, decode("BinaryRamsey.Paper.resilience"): "def"}, targets, "missing or different kind")
expect_fail({**decls, decode("ExtraAssumption"): "axiom"}, targets, "unexpected axiom set")
print("Target, event, packing step, theorem and axiom checks passed. Six table controls rejected.")
