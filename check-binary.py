"""Focused offline replay of Erdos338.Binary.classification and its corollaries."""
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
TARGETS = ("classification", "orders_from_set", "prefix_unconditional", "equality_unconditional",
           "sharp_orders", "sharp_prefix", "smaller_unconditional", "sharp_fixed", "sharp_adaptive")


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
            if (path / "Erdos338").exists() or (path / "BinaryComplete.olean").exists():
                continue
            libs.append(path)
    maths = [d for d in libs if (d / "Mathlib").is_dir()]
    require(len(maths) == 1, "Use a Lake environment with a single built Mathlib")
    rev = sp.check_output(["git", "rev-parse", "HEAD"], cwd=maths[0].parents[3], text=True).strip()
    require(rev == PROJECT["mathlib"], "Wrong Mathlib revision")

    pending = {"BinaryComplete"}
    sources = {}
    for module in reversed(PROJECT["order"]):
        if module not in pending:
            continue
        pending.remove(module)
        require(re.fullmatch(r"Binary[A-Za-z0-9_]+|ThreeSquaresLib\.[A-Za-z0-9_]+", module), module)
        path = ROOT / (module.replace(".", "/") + ".lean")
        require(path.is_file() and not path.is_symlink() and ROOT in path.resolve().parents, module)
        sources[module] = path.read_bytes()
        imports = re.findall(r"^(?:(?:public|meta|private) )*import ([\w.]+)\s*$",
                             sources[module].decode(), re.M)
        pending.update(m for m in imports if not m.startswith("Mathlib."))
    require(pending == {"Erdos338.Defs"} and len(sources) == 73, "Unexpected proof closure")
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

        goal = """import BinaryComplete
open Erdos338
example : Binary.Classification := Binary.classification
example {V : Set ℕ} (f : Binary.Family V) :
    basisOrder V = restrictedOrder V ↔ Binary.initial V 11 ∉ Binary.rows :=
  Binary.equality_unconditional f
"""
        names = ["Erdos338.Binary." + t for t in TARGETS]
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
        print("PASS binary classification and application")


if __name__ == "__main__":
    main()
