"""Focused offline replay of the sparse translates and fixed-data separation."""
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
    "Erdos338.Four.Pair.Shift.pp_even",
    "Erdos338.Four.Pair.Shift.pp_large",
    "Erdos338.Four.Pair.Shift.pp_strict",
    "Erdos338.Four.Pair.Shift.pp_cross",
    "Erdos338.Four.Pair.Shift.pp_close",
    "Erdos338.Four.Pair.Shift.shift_small",
    "Erdos338.Four.Pair.Shift.pp_b4",
    "Erdos338.Four.Pair.Shift.shifted_eq",
    "Erdos338.Four.Pair.Shift.fill_pair",
    "Erdos338.Four.Pair.Shift.fill_nonzero",
    "Erdos338.Four.Pair.Shift.fill_avoids",
    "Erdos338.Four.Pair.Shift.fill_small",
    "Erdos338.Four.Pair.Shift.fill_zero",
    "Erdos338.Four.Pair.Shift.pp_mod",
    "Erdos338.Four.Pair.Shift.offs_mod",
    "Erdos338.Four.Pair.Shift.Plus.bound",
    "Erdos338.Four.Pair.Shift.Minus.bound",
    "Erdos338.Four.Pair.Shift.Up.mod",
    "Erdos338.Four.Pair.Shift.Down.mod",
    "Erdos338.Four.Pair.Shift.core_pos",
    "Erdos338.Four.Pair.Shift.minimal",
    "Erdos338.Four.Pair.Shift.core_away",
    "Erdos338.Four.Pair.Shift.locate_cell",
    "Erdos338.Four.Pair.Shift.matched",
    "Erdos338.Four.Pair.Shift.Touch.symm",
    "Erdos338.Four.Pair.Shift.filtered",
    "Erdos338.Four.Pair.Shift.realised",
    "Erdos338.Four.Pair.Shift.exact_edge",
    "Erdos338.Four.Pair.Shift.hub_minimal",
    "Erdos338.Four.Pair.Shift.hub_empty",
    "Erdos338.Four.Pair.Shift.asLayout",
    "Erdos338.Four.Pair.Shift.hub_edge",
    "Erdos338.Four.Pair.Shift.threeAway",
    "Erdos338.Four.Pair.Shift.transfer",
    "Erdos338.Four.Pair.Shift.reflect",
    "Erdos338.Four.Pair.Shift.lift_vertex",
    "Erdos338.Four.Pair.Shift.lift_tetrahedron",
    "Erdos338.Four.Pair.Shift.ask",
    "Erdos338.Four.Pair.Shift.play",
    "Erdos338.Four.Pair.Shift.force",
    "Erdos338.Four.Pair.Shift.source_pos",
    "Erdos338.Four.Pair.Shift.columns",
    "Erdos338.Four.Pair.Shift.three",
    "Erdos338.Four.Pair.Shift.four",
    "Erdos338.Four.Pair.Shift.extension",
    "Erdos338.Four.Pair.Shift.extension_touch",
    "Erdos338.Four.Pair.Shift.row_failure",
    "Erdos338.Four.Pair.Shift.failures",
    "Erdos338.Four.Pair.Shift.repeated_line",
    "Erdos338.Four.Pair.Shift.same_prefix",
    "Erdos338.Four.Pair.Shift.masks",
    "Erdos338.Four.Pair.Shift.Ambiguity.extension",
    "Erdos338.Four.Pair.Shift.Ambiguity.necessary",
    "Erdos338.Four.Pair.Shift.Ambiguity.row_failure",
    "Erdos338.Four.Pair.Shift.Ambiguity.two_cells",
    "Erdos338.Four.Pair.Shift.Ambiguity.same_prefix",
    "Erdos338.Four.Pair.Shift.Ambiguity.failures",
    "Erdos338.Four.Pair.Shift.Ambiguity.masks",
    "Erdos338.Four.Pair.Shift.read_rate",
    "Erdos338.Four.Pair.Shift.local_game",
    "Erdos338.Four.Pair.Shift.game",
    "Erdos338.Four.Pair.Shift.positive",
    "Erdos338.Four.Pair.Shift.sparse",
    "Erdos338.Four.Pair.Shift.negative",
    "Erdos338.Four.Pair.Shift.decision",
    "Erdos338.Four.Pair.Shift.comb_gap",
    "Erdos338.Four.Pair.Shift.comb_clear",
    "Erdos338.Four.Pair.Shift.comb_even",
    "Erdos338.Four.Pair.Shift.even_transport",
    "Erdos338.Four.Pair.Shift.periodic_bad",
    "Erdos338.Four.Pair.Shift.periodic",
    "Erdos338.Four.Pair.Shift.start_iff",
    "Erdos338.Four.Pair.Shift.read_probe",
    "Erdos338.Four.Pair.Shift.finite_decision",
    "Erdos338.Four.Pair.Shift.both",
    "Erdos338.Four.Pair.Shift.Eight.strict",
    "Erdos338.Four.Pair.Shift.Eight.growth",
    "Erdos338.Four.Pair.Shift.Eight.least",
    "Erdos338.Four.Pair.Shift.Eight.exclude",
    "Erdos338.Four.Pair.Shift.Sharp.collisions",
    "Erdos338.Four.Pair.Shift.Sharp.missing",
    "Erdos338.Four.Pair.Shift.Sharp.exclude",
    "Erdos338.Four.Pair.Shift.Sharp.exclude_le",
    "Erdos338.Four.Pair.Shift.Sharp.admissible",
    "Erdos338.Four.Pair.Shift.sharp",
    "Erdos338.Four.bandsStrict",
    "Erdos338.Four.bands",
    "Erdos338.Four.Pair.Shift.Strategy.gap",
    "Erdos338.Four.Pair.Shift.Strategy.strict",
    "Erdos338.Four.Pair.Shift.Strategy.collisions",
    "Erdos338.Four.Pair.Shift.Strategy.observations",
    "Erdos338.Four.Pair.Shift.Strategy.win",
    "Erdos338.Four.Pair.Shift.Strategy.disable",
    "Erdos338.Four.Pair.Shift.Strategy.refute",
    "Erdos338.Four.Pair.Shift.Strategy.no_common",
    "Erdos338.Four.Pair.Shift.Strategy.separation",
    "Erdos338.Four.Pair.Shift.Strategy.first",
    "Erdos338.Four.Pair.Shift.delayed_prefix",
    "Erdos338.Four.Pair.Shift.delayed_neighbours",
    "Erdos338.Four.Pair.Shift.decoy_at",
    "Erdos338.Four.Pair.Shift.decoy",
    "Erdos338.Four.Pair.Shift.beyond",
    "Erdos338.Four.Pair.Shift.other_order",
    "Erdos338.Four.Pair.Shift.four_bits",
    "Erdos338.Four.Pair.Shift.FourBits.label",
    "Erdos338.Four.Pair.Shift.FourBits.recover_all",
    "Erdos338.Four.Pair.Shift.FourBits.change_one",
    "Erdos338.Four.Pair.Shift.FourBits.necessary",
    "Erdos338.Four.Pair.Shift.FourBits.lower",
    "Erdos338.Four.Pair.Shift.transcript",
    "Erdos338.Four.Pair.Shift.not_three",
    "Erdos338.Four.Pair.Shift.optimal"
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
            if (path / "Erdos338").exists() or (path / "ShiftOptimal.olean").exists():
                continue
            libs.append(path)
    maths = [d for d in libs if (d / "Mathlib").is_dir()]
    require(len(maths) == 1, "Use a Lake environment with a single built Mathlib")
    rev = sp.check_output(["git", "rev-parse", "HEAD"], cwd=maths[0].parents[3], text=True).strip()
    require(rev == PROJECT["mathlib"], "Wrong Mathlib revision")

    pending = {"ShiftOptimal"}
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
    require(pending == {"Erdos338.Defs"} and len(sources) == 49 and "Four" in sources, "Unexpected proof closure")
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

        goal = """import ShiftOptimal
set_option autoImplicit false
open Erdos338 Erdos338.Four Erdos338.Four.Pair
open Erdos338.Four.Pair.Shift
open scoped Classical
noncomputable section

def earlierHits (A : Set ℕ) (j : ℕ) : Finset ℕ :=
  (Finset.range j).filter fun i => 120 * pp i 0 ∉ A ∧
    ∃ x y : ℕ, (0 < x ∧ 120*x+3 ∉ A) ∧ (0 < y ∧ 120*y+3 ∉ A) ∧
      x ≠ y ∧ x+y = pp i 0 + pp j 0

def boundedCounts (A : Set ℕ) (r : ℕ) : Prop :=
  ∀ M, ∃ j, M ≤ j ∧ 120 * pp j 0 ∉ A ∧ (earlierHits A j).card ≤ r

theorem scalar (A : Set ℕ) (r : ℕ) : boundedCounts A r ↔ rate A r := by
  have pos (i : ℕ) : 0 < pp i 0 := by have := pp_large i 0; omega
  simp only [boundedCounts,earlierHits,rate,Light,neighbours,readP,readQ,pairs,pos,true_and]

variable {g : Network} {N b r T : ℕ} {Z Q : ℕ → Prop}
example (h : Layout g N b Z Q) (c : Clear g) :
    basisOrder (family N Q) = 3 ∧
    (restrictedOrder (family N Q) = 3 ↔ ∃ z, boundedCounts (family N Q) z) ∧
    (restrictedOrder (family N Q) = 4 ↔ ¬∃ z, boundedCounts (family N Q) z) := by
  obtain ⟨ordinary,yes,no⟩ := decision h c
  rw [ordinary] at yes
  simp only [scalar]
  exact ⟨ordinary,yes,no⟩

example (h : Layout g N b Z Q) (c : boundedCounts (family N Q) r)
    (x : ℕ → ℕ) (inc : StrictMono x) : tetrahedron (family N Q) 3 x (2*r+9) :=
  game h ((scalar _ _).mp c) inc

example (h : Layout g N b Z Q) (c : boundedCounts (family N Q) r)
    (x : ℕ → ℕ) (inc : StrictMono x) :
    Tree N x (2*r+9) 4 (fun R => ¬R 0 ∧ pairs R = pairs Q) :=
  four_bits h ((scalar _ _).mp c) inc

example (g : Network) (N : ℕ) (hb : 0 < b) (bb : b < 17) :
    ¬ Tree N (Strategy.x N) 9 3 (fun R => Layout g N b (fun _ => False) R) :=
  not_three g N hb bb le_rfl 9

example (h : Layout comb N b Z Q) (ht : 0 < T) (p : ∀ i ≥ N, Z (i+T) ↔ Z i) :
    restrictedOrder (family N Q) = 3 ↔ probe (family N Q) T :=
  (finite_decision h ht p).2.1

example (h : Layout g N b Z Q) (t : ℕ) (nt : N ≤ t)
    (small : (neighbours (source N) Q t).card ≤ r)
    (x : ℕ → ℕ) (inc : StrictMono x) (low : ∀ i < 2*r+9, x i < line (pp t 0)) :
    tetrahedron (family N Q) 3 x (2*r+9) :=
  local_game h nt small inc low

example : restrictedOrder (family 0 Sharp.Q) = 3 ∧
    (∀ m ≤ 8, ¬tetrahedron (family 0 Sharp.Q) 3 Eight.x m) :=
  ⟨sharp.2.2.2.1,fun _ le => Sharp.exclude_le le⟩

example (h : Layout g N b Z Q) (c : Clear g) (p : rate (family N Q) r)
    (x : ℕ → ℕ) (inc : StrictMono x) : True := by
  have _original := game h p inc
  have _order := positive h p
  have _equivalence := decision h c
  fail_if_success
    have _short : tetrahedron (family N Q) 3 x (2*r+8) := game h p inc
  fail_if_success
    have _swap : restrictedOrder (family N Q) = 4 := positive h p
  fail_if_success
    have _sign : restrictedOrder (family N Q) = 4 ↔ ∃ z, rate (family N Q) z :=
      (decision h c).2.2
  trivial
end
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
        print("PASS sparse translates, order decision, hidden rows, controls and kernel replay")


if __name__ == "__main__":
    main()
