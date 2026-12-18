"""Check the AFPublic module inventory and dependency direction before Lake runs."""
from pathlib import Path
import re
import sys
import tomllib

root = Path(__file__).resolve().parents[1]
# TauCeti is pinned in the manifest through the existing dependencies.
allowed = {"AFPublic", "Mathlib", "LGV", "RealRooted", "TauCeti", "Lean", "Std", "Init"}
modules = sorted((root / "AFPublic").rglob("*.lean"))
config = tomllib.loads((root / "lakefile.toml").read_text())
entries = next(lib["globs"] for lib in config["lean_lib"] if lib["name"] == "AFPublic")
imports = {}
for path in [root / "AFPublic.lean", *modules]:
    name = ".".join(path.relative_to(root).with_suffix("").parts)
    imports[name] = set()
    for i, line in enumerate(path.read_text().splitlines(), 1):
        if re.search(r"\b(sorry|admit|native_decide|axiom)\b", line):
            sys.exit(f"{path}:{i}: check proof or comment")
        m = re.match(r"\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?(\S+)", line)
        if not m:
            continue
        dep = m[1]
        if dep.split(".")[0] not in allowed:
            sys.exit(f"{path}:{i}: unexpected import {dep}")
        if dep == "AFPublic" or dep.startswith("AFPublic."):
            if name.startswith("AFPublic.Shared.") and not dep.startswith("AFPublic.Shared."):
                sys.exit(f"{path}:{i}: shared module imports {dep}")
            imports[name].add(dep)

# The two entry points are built and audited in separate Lean environments.
seen = set()
pending = list(entries)
while pending:
    name = pending.pop()
    if name not in imports:
        sys.exit(f"Missing Lean source for {name}")
    if name not in seen:
        seen.add(name)
        pending.extend(imports[name])
if not modules or seen != imports.keys():
    sys.exit(f"Unreachable modules: {sorted(imports.keys() - seen)}")
print(f"Checked {len(modules)} modules across {len(entries)} entry points.")
