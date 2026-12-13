"""Check the AFPublic module inventory and dependency direction before Lake runs."""
from pathlib import Path
import re
import sys

root = Path(__file__).resolve().parents[1]
modules = sorted((root / "AFPublic").rglob("*.lean"))
expected = {".".join(p.relative_to(root).with_suffix("").parts) for p in modules}
imports = set(re.findall(r"^public import (\S+)$", (root / "AFPublic.lean").read_text(), re.M))
if not expected or expected != imports:
    sys.exit(f"Check AFPublic.lean imports: {sorted(expected ^ imports)}")
for path in [root / "AFPublic.lean", *modules]:
    text = path.read_text()
    for i, line in enumerate(text.splitlines(), 1):
        if re.search(r"\b(sorry|admit|native_decide|axiom)\b", line):
            sys.exit(f"{path}:{i}: check proof or comment")
        m = re.match(r"\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([^.\s]+)", line)
        if m and m[1] not in {"AFPublic", "Mathlib", "LGV", "RealRooted", "Lean", "Std", "Init"}:
            sys.exit(f"{path}:{i}: unexpected import {m[1]}")
print(f"Checked {len(modules)} modules.")
