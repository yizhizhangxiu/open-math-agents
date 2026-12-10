"""Rebuild the historical proofs with lake env python /path/to/evidence/verify.py."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

args = argparse.ArgumentParser(description=__doc__)
args.add_argument("--sources-only", action="store_true")
args = args.parse_args()
root = Path(__file__).resolve().parent
manifest = json.loads((root / "verified-sources.json").read_text(encoding="utf-8"))
modules = manifest["modules"]
for entry in modules:
    source = Path(*entry["name"].split(".")).with_suffix(".lean")
    data = (root / source).read_bytes()
    if hashlib.sha256(data).hexdigest() != entry["sourceSha256"]:
        raise SystemExit(f"{source} differs from the compiled input")
    if "upstream" in entry:
        blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
        if blob != entry["upstream"]["remoteBlob"]:
            raise SystemExit(f"{source} differs from the upstream Git blob")
print(f"Verified {len(modules)} source hashes.", flush=True)
if args.sources_only:
    raise SystemExit(0)

project = Path.cwd()
lean_path = os.environ.get("LEAN_PATH")
if lean_path is None:
    raise SystemExit("Run via lake env from the pinned formal-conjectures checkout.")
version = subprocess.check_output(["lean", "--version"], text=True).strip()
mathlib = subprocess.check_output(
    ["git", "-C", ".lake/packages/mathlib", "rev-parse", "HEAD"], text=True
).strip()
if "version 4.33.1," not in version or mathlib != manifest["mathlib"]:
    raise SystemExit(f"Expected Lean 4.33.1 and Mathlib {manifest['mathlib']}, got {version} and {mathlib}.")

with TemporaryDirectory(prefix="yang-mills-leaves-") as build:
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(
        [build] + [str((project / path).resolve()) for path in lean_path.split(os.pathsep) if path]
    )
    for entry in modules:
        source = Path(*entry["name"].split(".")).with_suffix(".lean")
        output = Path(build) / source.with_suffix(".olean")
        output.parent.mkdir(parents=True, exist_ok=True)
        strict = [] if "upstream" in entry else ["-DwarningAsError=true"]
        print(entry["name"], flush=True)
        subprocess.run(
            ["lean", "-j", "1", *strict, "-o", str(output), str(source)],
            cwd=root, env=env, check=True
        )
    audit = subprocess.run(
        ["lean", "-j", "1", "-DwarningAsError=true", "Audit.lean"],
        cwd=root, env=env, check=True, stdout=subprocess.PIPE, encoding="utf-8"
    ).stdout
    print(audit, end="", flush=True)
    actual = {
        name: {dep.strip() for dep in deps.split(",") if dep.strip()}
        for name, deps in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", audit)
    }
    for name in re.findall(r"'([^']+)' does not depend on any axioms", audit):
        actual[name] = set()
    requested = set(manifest["priorAudit"])
    allowed = set(manifest["axioms"])
    if set(actual) != requested or any(deps - allowed for deps in actual.values()):
        raise SystemExit("The axiom audit is incomplete or contains unexpected dependencies.")
    print(f"Audited {len(actual)} declarations. Allowed axioms: {', '.join(sorted(allowed))}.")
