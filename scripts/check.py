#!/usr/bin/env python3
"""Check a fresh, local copy. The original .lake tree is never read or cleaned."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import os
import re
import shutil
import subprocess

ROOT = Path(__file__).resolve().parents[1]
FORMAL = ROOT / "formal"
PIN = "leanprover/lean4:v4.33.1"
COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}


def require(ok, msg):
    if not ok:
        raise SystemExit(msg)


def run(folder, args):
    env = dict(os.environ)
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LAKE_PACKAGES_DIR"):
        env.pop(key, None)
    p = subprocess.run(args, cwd=folder, env=env, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, text=True)
    require(p.returncode == 0, f"{args} failed\n{p.stdout}")
    require("warning:" not in p.stdout, f"warnings for {args}\n{p.stdout}")
    return p.stdout


def declarations(folder):
    """All manually named declarations in our simple, unqualified Lean style."""
    names = []
    for path in sorted((folder / "P15").glob("*.lean")):
        stack = []
        src = path.read_text()
        code = re.sub(r"/-.*?-/", "", src, flags=re.S)
        code = re.sub(r"--[^\n]*", "", code)
        require(not re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|partial|native_decide|"
                              r"implemented_by|extern|opaque|run_tac|elab|macro)\b", code),
                f"unexpected proof or metaprogramming escape in {path.name}")
        for line in code.splitlines():
            if not line.strip() or line.startswith(" "):
                continue
            parts = line.split()
            if parts[0] == "namespace":
                stack.append(parts[1])
            elif parts[0] == "section":
                stack.append("")
            elif parts[0] == "end":
                require(stack.pop() == (parts[1] if len(parts) > 1 else ""), line)
            elif parts[0] in ("theorem", "def", "structure", "abbrev", "inductive"):
                names.append(".".join([s for s in stack if s] + [parts[1]]))
            elif re.fullmatch(r"universe(?: [a-z]+)+", line):
                continue
            elif parts[0] not in ("import", "variable", "open", "set_option"):
                raise SystemExit(f"review new top-level syntax in {path.name}: {line}")
        require(not stack, f"unterminated namespace in {path}")
    require(names and len(set(names)) == len(names), "bad declaration inventory")
    return sorted(names)


def audit(folder):
    names = declarations(folder)
    src = "import P15\n" + "".join(f"#print axioms {n}\n" for n in names)
    (folder / "AxiomAudit.lean").write_text(src)
    output = run(folder, ["lake", "env", "lean", "AxiomAudit.lean"])
    results = {}
    for n, ax in re.findall(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",
                            output):
        results[n] = sorted(v.strip() for v in ax.split(",") if v.strip())
        require(set(results[n]) <= ALLOWED, f"bad axioms for {n}: {results[n]}")
    require(sorted(results) == names, "missing or unexpected axiom report")
    return results


def verify():
    (ROOT / ".work").mkdir(exist_ok=True)
    with TemporaryDirectory(dir=ROOT / ".work", prefix="clean-") as tmp:
        p = Path(tmp)
        inputs = ["lakefile.toml", "lake-manifest.json", "lean-toolchain", "P15.lean",
                  "Smoke.lean", "audit.json"]
        inputs += sorted(f"P15/{q.name}" for q in (FORMAL / "P15").glob("*.lean"))
        (p / "P15").mkdir()
        for name in inputs:
            shutil.copyfile(FORMAL / name, p / name)
        require((p / "lean-toolchain").read_text().strip() == PIN, "wrong toolchain pin")
        require(not json.loads((p / "lake-manifest.json").read_text())["packages"], "dependencies changed")
        version = run(p, ["lake", "env", "lean", "--version"]).strip()
        require("version 4.33.1," in version and COMMIT in version, version)
        print(version, flush=True)
        run(p, ["lake", "build"])
        mods = {"P15"} | {f"P15.{q.stem}" for q in (p / "P15").glob("*.lean")}
        targets = {".".join(q.relative_to(p / ".lake/build/lib/lean").with_suffix("").parts)
                   for q in (p / ".lake/build/lib/lean").rglob("*.olean")}
        require(mods == targets, f"module inventory mismatch {targets ^ mods}")
        print(f"Clean build passed for {len(mods)} modules", flush=True)
        print(run(p, ["lake", "env", "lean", "-DwarningAsError=true", "Smoke.lean"]).strip())
        actual = audit(p)
        expected = json.loads((p / "audit.json").read_text())
        diff = sorted(n for n in set(actual) | set(expected) if actual.get(n) != expected.get(n))
        require(not diff, f"axiom inventory changed for {diff}")
        print(f"Exact dependency sets passed for {len(actual)} declarations")
        for a, count in sorted(Counter(map(tuple, actual.values())).items()):
            print(f"  {count}  {', '.join(a) or 'none'}")
        print("Use of Classical.choice", [n for n,v in actual.items() if "Classical.choice" in v],
              flush=True)
        normal = run(p, ["lake", "env", "leanchecker", "-v", "P15"])
        replayed = set(re.findall(r"^replaying (\S+)", normal, re.M))
        require(mods == replayed, f"kernel replay mismatch {mods ^ replayed}")
        print(f"Module kernel replay passed for {len(mods)} modules", flush=True)
        fresh = run(p, ["lake", "env", "leanchecker", "-v", "--fresh", "P15"])
        require("replaying P15 with --fresh" in fresh, fresh)
        print("Fresh kernel replay passed including imports")
        digest = sha256()
        for name in inputs:
            data = (p / name).read_bytes()
            require(data == (FORMAL / name).read_bytes(), f"changed during check: {name}")
            digest.update(name.encode() + b"\0" + sha256(data).digest())
        print("Formal input SHA-256", digest.hexdigest())
        print("PASS")


if __name__ == "__main__":
    verify()
