#!/usr/bin/env python3
import re
import sys
from pathlib import Path

root = Path(__file__).resolve().parent.parent
allowed = {"propext", "Classical.choice", "Quot.sound"}
files = sorted((root / "WilsonBridge").glob("*.lean"))
names = []
for p in files:
    source = p.read_text()
    for token in (r"\bsorry\b", r"\badmit\b", r"\bnative_decide\b", r"(?m)^\s*axiom\b"):
        if re.search(token, source):
            raise SystemExit(f"Forbidden token {token}: {p.name}")
    names += re.findall(r"(?m)^theorem\s+([A-Za-z0-9_]+)", source)
log = Path(sys.argv[1]).read_text()
results = dict(re.findall(r"'WilsonBridge\.([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", log))
if len(names) != len(set(names)) or set(names) != set(results):
    raise SystemExit(f"Theorem audit mismatch: missing={set(names)-set(results)}, extra={set(results)-set(names)}")
for name, axioms in results.items():
    extra = {a.strip() for a in axioms.split(",") if a.strip()} - allowed
    if extra:
        raise SystemExit(f"{name}: unexpected axioms {extra}")
print(f"Verified {len(names)} theorem declarations; no nonstandard axioms.")
