"""Focused offline replay of the uniform graph bound and arbitrary failure patterns."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess as sp
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
PROJECT = json.loads((ROOT / "project.json").read_text())
TARGETS = ("Band.clique", "Data.clique", "Data.orders", "Example.data", "Example.same_marks",
           "Example.ordinary", "Example.uniform", "Example.pattern", "Example.arbitrary")


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def main():
    if len(sys.argv) != 2:
        raise SystemExit("Pass the pinned Erdos338/Defs.lean as the sole argument.")
    defs = Path(sys.argv[1]).resolve(strict=True)
    pins = dict(reversed(line.split("  ", 1)) for line in (ROOT / "sources.sha256").read_text().splitlines())
    require(hashlib.sha256(defs.read_bytes()).hexdigest() == pins["Erdos338/Defs.lean"], "Wrong Defs.lean")
    version = sp.check_output(["lean", "--version"], text=True).strip()
    require("version 4.36.0," in version, version)
    print(version)
    libs = []
    for entry in os.environ["LEAN_PATH"].split(os.pathsep):
        path = Path(entry).resolve()
        if path.parts[-4:] == (".lake", "build", "lib", "lean") and path.is_dir() and path not in libs:
            if (path / "Erdos338").exists() or (path / "ShellExamples.olean").exists():
                continue
            libs.append(path)
    maths = [d for d in libs if (d / "Mathlib").is_dir()]
    require(len(maths) == 1, "Use a Lake environment with a single built Mathlib")
    rev = sp.check_output(["git", "rev-parse", "HEAD"], cwd=maths[0].parents[3], text=True).strip()
    require(rev == PROJECT["mathlib"], "Wrong Mathlib revision")

    pending = {"ShellExamples"}
    sources = {}
    for module in reversed(PROJECT["order"]):
        if module not in pending:
            continue
        pending.remove(module)
        require(re.fullmatch(r"[A-Za-z0-9_]+", module), module)
        path = ROOT / (module.replace(".", "/") + ".lean")
        require(path.is_file() and not path.is_symlink() and ROOT in path.resolve().parents, module)
        sources[module] = path.read_bytes()
        imports = re.findall(r"^(?:(?:public|meta|private) )*import ([\w.]+)\s*$",
                             sources[module].decode(), re.M)
        pending.update(m for m in imports if not m.startswith("Mathlib."))
    require(pending == {"Erdos338.Defs"} and len(sources) == 16 and "Four" in sources, "Unexpected proof closure")
    sources["Erdos338.Defs"] = defs.read_bytes()

    with tempfile.TemporaryDirectory() as work:
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join([work, *map(str, libs)])
        flags = ["lean", "-j1", "-s65520", "-E", "hasSorry", "-DwarningAsError=true", "-Dformat.width=1000000"]
        for i, (module, data) in enumerate(reversed(sources.items()), 1):
            name = module.replace(".", "/")
            p = Path(work) / (name + ".lean")
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_bytes(data)
            sp.run([*flags, "-o", name + ".olean", name + ".lean"], cwd=work, env=env, check=True)
            print(f"{i}/{len(sources)} {module}", flush=True)

        goal = """import ShellExamples
open Erdos338 Erdos338.Four Erdos338.Four.Shell
example {A : Set ℕ} {h q d L M k : ℕ} (a : Data A h q d L M k)
    (x : ℕ → ℕ) (inc : StrictMono x) :
    tetrahedron A h x (L + d + 2*q + 8*k + 8) :=
  a.clique inc
example (t : ℕ) (D : ℕ → Prop) (i : ℕ) (hi : i < t) :
    collision (Example.base t D) 3 (Example.site t i + 17) ∧
    (Example.site t i + 17 ∉ resSumset (Example.base t D) 3 ↔ D i) :=
  Example.pattern D hi
"""
        names = ["Erdos338.Four.Shell." + t for t in TARGETS]
        goal += "".join("#print axioms " + n + "\n" for n in names)
        (Path(work) / "Inspect.lean").write_text(goal)
        report = sp.check_output([*flags, "-o", "Inspect.olean", "Inspect.lean"],
                                 cwd=work, env=env, text=True)
        print(report, end="")
        rows = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", report)
        require([n for n, _ in rows] == names, "Missing axiom report")
        for n, ax in rows:
            require(set(ax.split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}, n)
        sp.run(["leanchecker", "--fresh", "-v", "Inspect"], cwd=work, env=env, check=True)
        print("PASS graph bound and arbitrary failure patterns")


if __name__ == "__main__":
    main()
