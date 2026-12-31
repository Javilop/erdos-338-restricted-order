"""Focused offline replay of the sumset matrix test, two orders and exact thresholds."""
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
TARGETS = [
    "Erdos338.Four.Lens.escape",
    "Erdos338.Four.Lens.of_colouring",
    "Erdos338.Four.Lens.safe_of_six",
    "Erdos338.Four.Lens.mix_bound",
    "Erdos338.Four.Lens.move",
    "Erdos338.Four.Lens.prefix_game",
    "Erdos338.Four.Lens.all_game",
    "Erdos338.Four.Lens.late_meet",
    "Erdos338.Four.Lens.different",
    "Erdos338.Four.Lens.slot_mem",
    "Erdos338.Four.Lens.slot_P",
    "Erdos338.Four.Lens.slot_Q",
    "Erdos338.Four.Lens.center_mem",
    "Erdos338.Four.Lens.columns",
    "Erdos338.Four.Lens.slot_prefix",
    "Erdos338.Four.Lens.slot_three",
    "Erdos338.Four.Lens.slot_near",
    "Erdos338.Four.Lens.slot_choice",
    "Erdos338.Four.Lens.atP",
    "Erdos338.Four.Lens.atQ",
    "Erdos338.Four.Lens.row_cases",
    "Erdos338.Four.Lens.ordinary",
    "Erdos338.Four.Lens.four",
    "Erdos338.Four.Lens.fails",
    "Erdos338.Four.Lens.route",
    "Erdos338.Four.Lens.least",
    "Erdos338.Four.Lens.hole_bad",
    "Erdos338.Four.Lens.supply",
    "Erdos338.Four.Lens.local_force",
    "Erdos338.Four.Lens.force",
    "Erdos338.Four.Lens.read",
    "Erdos338.Four.Lens.positive",
    "Erdos338.Four.Lens.negative",
    "Erdos338.Four.Lens.decision",
    "Erdos338.Four.Lens.point_strict",
    "Erdos338.Four.Lens.point_even",
    "Erdos338.Four.Lens.digit_six",
    "Erdos338.Four.Lens.Mask.read_col",
    "Erdos338.Four.Lens.Mask.nonzero",
    "Erdos338.Four.Lens.Mask.split_col",
    "Erdos338.Four.Lens.Mask.fixed",
    "Erdos338.Four.Lens.Window.sparse",
    "Erdos338.Four.Lens.Window.even",
    "Erdos338.Four.Lens.Window.neatP",
    "Erdos338.Four.Lens.Window.neatPacket",
    "Erdos338.Four.Lens.Window.packet_point",
    "Erdos338.Four.Lens.Window.big_pair",
    "Erdos338.Four.Lens.Window.active_bound",
    "Erdos338.Four.Lens.Window.unique_pair",
    "Erdos338.Four.Lens.Window.optional",
    "Erdos338.Four.Lens.Window.data",
    "Erdos338.Four.Lens.Window.distinct",
    "Erdos338.Four.Lens.Window.window_decision",
    "Erdos338.Four.Lens.Window.packet_rank",
    "Erdos338.Four.Lens.Window.packet_positive",
    "Erdos338.Four.Lens.Window.first_section",
    "Erdos338.Four.Lens.Window.toggle",
    "Erdos338.Four.Lens.Window.collides",
    "Erdos338.Four.Lens.Window.hidden",
    "Erdos338.Four.Lens.Window.other",
    "Erdos338.Four.Lens.Window.other_prefix",
    "Erdos338.Four.Lens.Window.negative_probe",
    "Erdos338.Four.Lens.Window.sample",
    "Erdos338.Four.Lens.Window.distinguish",
    "Erdos338.Four.Lens.Twin.cols",
    "Erdos338.Four.Lens.Twin.no_mark",
    "Erdos338.Four.Lens.Twin.one_colour",
    "Erdos338.Four.Lens.Twin.two_colours",
    "Erdos338.Four.Lens.Twin.top",
    "Erdos338.Four.Lens.Twin.orders",
    "Erdos338.Four.Lens.Twin.failure_iff",
    "Erdos338.Four.Lens.Twin.same",
    "Erdos338.Four.Lens.Twin.low",
    "Erdos338.Four.Lens.mono",
    "Erdos338.Four.Lens.twins",
    "Erdos338.Four.Lens.no_location_rule"
]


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
            if (path / "Erdos338").exists() or (path / "LensMain.olean").exists():
                continue
            libs.append(path)
    maths = [d for d in libs if (d / "Mathlib").is_dir()]
    require(len(maths) == 1, "Use a Lake environment with a single built Mathlib")
    rev = sp.check_output(["git", "rev-parse", "HEAD"], cwd=maths[0].parents[3], text=True).strip()
    require(rev == PROJECT["mathlib"], "Wrong Mathlib revision")

    pending = {"LensMain"}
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
    require(pending == {"Erdos338.Defs"} and len(sources) == 33 and "Four" in sources, "Unexpected proof closure")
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

        goal = """import LensMain
set_option autoImplicit false
open Erdos338 Erdos338.Four Erdos338.Four.Lens
namespace AuditLens

def ground (P Q H : ℕ → Prop) : Set ℕ :=
  {a | a = 1 ∨ a = 4 ∨ a = 13 ∨ ∃ b,
    (0 < b ∧ (∀ i, P i → b+1 ≠ 200*i ∧ b+5 ≠ 200*i) ∧
      (∀ i, Q i → b+4 ≠ 200*i) ∧ (∀ i, H i →
        b ≠ 200*i ∧ b+1 ≠ 200*i ∧ b+2 ≠ 200*i ∧ b+4 ≠ 200*i ∧
        b+5 ≠ 200*i ∧ b+8 ≠ 200*i)) ∧ a = 3*b}

def raw (B : Set ℕ) : Prop :=
  let p := fun i : ℕ => 0 < i ∧ 600*i ∈ B ∧ 600*i-3 ∉ B
  let q := fun i : ℕ => 0 < i ∧ 600*i ∈ B ∧ 600*i-12 ∉ B
  let h := fun i : ℕ => 0 < i ∧ 600*i ∉ B
  let l := fun i : ℕ => i = 0 ∨ p i
  ∃ r : ℕ, ∀ N : ℕ, ∃ M : Matrix (Fin (N+1)) (Fin (N+1)) (ZMod 2),
    M.rank ≤ r ∧ (∀ i, p i.val → M i i = 1) ∧
    ∀ i j, (p i.val ∧ p j.val ∧
      (∃ u v, q u ∧ q v ∧ u ≠ v ∧ u+v = i.val+j.val) ∧
      ∃ x z, l x ∧ l z ∧ x < i.val ∧ i.val < z ∧ z < j.val ∧
        (x+i.val+z < j.val ∨ ∃ a b, h a ∧ l b ∧ 2*(a+b) = x+i.val+z+j.val)) →
      M i j = 0

def success (A : Set ℕ) (m : ℕ) : Prop :=
  ∀ x : ℕ → ℕ, StrictMono x →
    (∀ i < m, ∃ R : Multiset ℕ, (∀ a ∈ R, a ∈ A ∧ 0 < a) ∧ R.card ≤ 3 ∧ ¬R.Nodup ∧ R.sum = x i) →
    ∃ a b c d : ℕ, a < b ∧ b < c ∧ c < d ∧
      a ∈ resSumset A 3 ∧ b ∈ resSumset A 3 ∧ c ∈ resSumset A 3 ∧ d ∈ resSumset A 3 ∧
      (∃ i j : ℕ, i < j ∧ j < m ∧ x i + x j = a+b) ∧
      (∃ i j : ℕ, i < j ∧ j < m ∧ x i + x j = a+c) ∧
      (∃ i j : ℕ, i < j ∧ j < m ∧ x i + x j = b+c) ∧
      (∃ i j : ℕ, i < j ∧ j < m ∧ x i + x j = a+d) ∧
      (∃ i j : ℕ, i < j ∧ j < m ∧ x i + x j = b+d) ∧
      (∃ i j : ℕ, i < j ∧ j < m ∧ x i + x j = c+d)

variable {P Q H : ℕ → Prop} {N r : ℕ}
example (B : Set ℕ) : raw B ↔ criterion B := Iff.rfl
example : ground P Q H = basis P Q H := rfl
example (B : Set ℕ) (m : ℕ) : success B m ↔ works B m := Iff.rfl

example (c : Columns P Q H) (e : allEven P) (s : uniqueSix P)
    (sep : separated P Q) (fin : ∃ K, ∀ i, H i → i ≤ K) :
    basisOrder (ground P Q H) = 3 ∧
    (restrictedOrder (ground P Q H) = basisOrder (ground P Q H) ↔ raw (ground P Q H)) ∧
    (¬raw (ground P Q H) → restrictedOrder (ground P Q H) = 4) :=
  decision c e s sep fin

example (c : Columns P Q H) (e : allEven P) (s : safe P) (u : bound P Q H r) :
    success (ground P Q H) (2*r+5) := fun _ h g => force c e s u h g

example : success (Twin.A 1) 7 ∧ ¬success (Twin.A 1) 6 ∧
    success (Twin.A 0) 9 ∧ ¬success (Twin.A 0) 8 :=
  ⟨Twin.top.1,Twin.low.1,Twin.top.2,Twin.low.2⟩

example : ∀ n, (collision (Twin.A 1) 3 n ∧ n ∉ resSumset (Twin.A 1) 3) ↔
    (collision (Twin.A 0) 3 n ∧ n ∉ resSumset (Twin.A 0) 3) := Twin.same

example : ¬∃ f : Set ℕ → ℕ, ∀ B : Set ℕ, basisOrder B = 3 → restrictedOrder B = 3 →
    exactSize B (f {n | collision B 3 n ∧ n ∉ resSumset B 3}) := no_location_rule

example (N : ℕ) : restrictedOrder (Window.A N (Window.P N)) = 4 ∧
    ∀ i ≤ N, row (point N i) ≤ row (point N N) ∧
    collision (Window.A N (Window.P N)) 3 (row (point N i)) ∧
    row (point N i) ∉ resSumset (Window.A N (Window.P N)) 3 :=
  ⟨(Window.other_prefix N).1,(Window.other_prefix N).2.1⟩

example (c : Columns P Q H) (e : allEven P) (s : safe P) (mat : bound P Q H r)
    (x : ℕ → ℕ) (inc : StrictMono x) : True := by
  have _good : (∀ i < 2*r+5, collision (basis P Q H) 3 (x i)) →
      tetrahedron (basis P Q H) 3 x (2*r+5) := force c e s mat inc
  fail_if_success
    have _short : (∀ i < 2*r+4, collision (basis P Q H) 3 (x i)) →
        tetrahedron (basis P Q H) 3 x (2*r+4) := force c e s mat inc
  fail_if_success
    have _reversed : success (Twin.A 0) 7 := Twin.top.1
  fail_if_success
    have _order : restrictedOrder (Window.A N (Window.P N)) = 3 := Window.other N
  fail_if_success
    have _negative : ¬success (Twin.A 1) 7 := Twin.low.1
  fail_if_success
    have _changed : (∀ i < 2*r+5, collision (basis P Q H) 3 (x i)) →
        tetrahedron (basis P Q H) 2 x (2*r+5) := force c e s mat inc
  trivial
end AuditLens
"""
        names = TARGETS
        goal += "".join("#print axioms " + n + "\n" for n in names)
        (Path(work) / "Inspect.lean").write_text(goal)
        report = sp.check_output([*flags, "-o", "Inspect.olean", "Inspect.lean"],
                                 cwd=work, env=env, text=True)
        print(report, end="")
        rows = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", report)
        require([n for n, _ in rows] == names, "Missing axiom report")
        for n, ax in rows:
            require(not ax or set(ax.split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}, n)
        sp.run(["leanchecker", "--fresh", "-v", "Inspect"], cwd=work, env=env, check=True)
        print("PASS sumset matrix, hidden inputs, exact thresholds, controls and kernel replay")


if __name__ == "__main__":
    main()
