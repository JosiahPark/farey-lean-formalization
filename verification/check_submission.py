"""Check alignment with a separate checkout, without attempting to replace Comparator."""
import json
import re
import sys
from pathlib import Path

dev = Path(__file__).resolve().parents[1]
if len(sys.argv) != 2:
    raise SystemExit("Usage: python3 verification/check_submission.py ../farey-palomar")
pkg = Path(sys.argv[1])
groups = json.loads((dev / "tools/palomar.json").read_text())
audit = json.loads((dev / "verification/STATUS.json").read_text())
comparison = json.loads((pkg / "comparator.json").read_text())
expected = ["FareyStatement." + n for group in groups.values() for n in group]
if comparison["theorem_names"] != expected:
    raise SystemExit("Comparator selection or order differs from tools/palomar.json")
if (dev / "lean-toolchain").read_bytes() != (pkg / "lean-toolchain").read_bytes():
    raise SystemExit("Lean toolchain mismatch")


def signature(source, name):
    """These targets have no local let-bindings before their final proof assignment."""
    pattern = r"^theorem " + re.escape(name) + r"\s+(.+?) :="
    matches = re.findall(pattern, source, re.M | re.S)
    if len(matches) != 1:
        raise SystemExit(f"Expected one declaration of {name}")
    return " ".join(matches[0].split())


challenge = (pkg / "Challenge.lean").read_text()
solution = (pkg / "Solution.lean").read_text()
for target in expected:
    name = target.removeprefix("FareyStatement.")
    entry = audit[name]
    path = entry["source"].split("#")[0]
    baseline = signature((dev / path).read_text(), name)
    if any(signature(text, name) != baseline for text in (challenge, solution, (pkg / path).read_text())):
        raise SystemExit(f"Statement drift for {target}")
    if set(entry["axioms"]) - {"propext", "Classical.choice", "Quot.sound"}:
        raise SystemExit(f"Unexpected development axiom for {target}")
print(f"Aligned {len(expected)} signatures across {len(groups)} labels. Run the package checks separately.")
