"""Focused offline replay of the pair-sum decision theorem and controls."""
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
TARGETS = ("Game.clique", "certificate", "force", "coverage", "inverse", "decision",
           "readBack", "fromSet_iff", "exactOrders", "shiftedStop", "minusRun",
           "both", "independentFailures", "noBound", "Noise.unlinked",
           "Noise.noRunFour", "Noise.contrast", "Param.positive", "Param.negative",
           "Param.fortyOne", "Param.orders", "Param.recover", "Param.hidden",
           "Color.positive", "Color.fiftySeven", "Color.orders", "Color.unlinked")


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
            if (path / "Erdos338").exists() or (path / "PairFamily.olean").exists():
                continue
            libs.append(path)
    maths = [d for d in libs if (d / "Mathlib").is_dir()]
    require(len(maths) == 1, "Use a Lake environment with a single built Mathlib")
    rev = sp.check_output(["git", "rev-parse", "HEAD"], cwd=maths[0].parents[3], text=True).strip()
    require(rev == PROJECT["mathlib"], "Wrong Mathlib revision")

    pending = {"PairColor", "PairHidden", "PairNoBound", "PairContrast"}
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
    require(pending == {"Erdos338.Defs"} and len(sources) == 32 and "Four" in sources, "Unexpected proof closure")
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

        goal = """import PairColor
import PairHidden
import PairNoBound
import PairContrast
open Erdos338 Erdos338.Four Erdos338.Four.Pair
variable {P Q E W : ℕ → Prop}
example (p : B4 P) {k : ℕ} (hk : 0 < k) (s : ¬ Run (shadow P Q E W) k)
    (x : ℕ → ℕ) (inc : StrictMono x) :
    tetrahedron (basis P Q E W) 3 x (8*k+9) :=
  force p hk s inc
example (p : B4 P) (q : B4 Q) (p0 : ¬ P 0) (q0 : ¬ Q 0) :
    basisOrder (basis P Q E W) = 3 ∧
    (restrictedOrder (basis P Q E W) = 3 ↔ fromSet (basis P Q E W)) ∧
    (restrictedOrder (basis P Q E W) = 4 ↔ ¬ fromSet (basis P Q E W)) :=
  exactOrders p q p0 q0
example :
    ∃ U V : ℕ → ℕ → Prop, varied U ∧ varied V ∧
      ∀ i, basisOrder (member (U i)) = 3 ∧ basisOrder (member (V i)) = 3 ∧
        fromSet (member (U i)) ∧ ¬ fromSet (member (V i)) ∧
        (∀ x : ℕ → ℕ, StrictMono x → tetrahedron (member (U i)) 3 x 41) ∧
        restrictedOrder (member (U i)) = 3 ∧ restrictedOrder (member (V i)) = 4 :=
  both
example {a : ℕ} (ha : 2 ≤ a) :
    basisOrder (member (Param.gate a)) = 3 ∧
    (restrictedOrder (member (Param.gate a)) = 3 ↔ ¬ ∃ m : ℕ, a = 2^m) ∧
    (restrictedOrder (member (Param.gate a)) = 4 ↔ ∃ m : ℕ, a = 2^m) :=
  Param.orders ha
example {A : Set ℕ} (input : ∃ a : ℕ, 2 ≤ a ∧ A = member (Param.gate a)) :
    (∃ x y, Param.scan A x y) ∧ basisOrder A = 3 ∧
    ∀ x y, Param.scan A x y →
      (restrictedOrder A = 3 ↔ ¬ ∃ m : ℕ, Param.pick A x y = 2^m) ∧
      (restrictedOrder A = 4 ↔ ∃ m : ℕ, Param.pick A x y = 2^m) :=
  Param.hidden input
example {a : ℕ} (ha : 2 ≤ a) (c : ℕ → Bool) :
    basisOrder (Color.member a c) = 3 ∧
    (restrictedOrder (Color.member a c) = 3 ↔ ¬ ∃ m : ℕ, a = 2^m) ∧
    (restrictedOrder (Color.member a c) = 4 ↔ ∃ m : ℕ, a = 2^m) :=
  Color.orders ha c
"""
        names = ["Erdos338.Four.Pair." + t for t in TARGETS]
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
        print("PASS pair-sum decision, two infinite sequences and controls")


if __name__ == "__main__":
    main()
