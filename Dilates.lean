import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Coordinatewise products, using rational coefficients and one fixed dilation
    factor. The answer is a simultaneous invariance of a single space.
    Its definition makes no representation or exceptional-set queries.
    The h additional symbols span arbitrary constants at the h dilations. -/
noncomputable section
namespace Erdos338.Dilations
open Finset Polynomial
abbrev Perm (h : ℕ) := Equiv.Perm (Fin h)
abbrev Cell (h : ℕ) := Perm h → ℚ
abbrev Columns (h : ℕ) := Polynomial (Cell h)
variable {h : ℕ}

def labels (A : Set ℕ) (h : ℕ) : Set ℕ :=
  {t | t < h ∨ (h < t ∧ t-h ∈ A)}

def rev (i : Fin h) : ℕ := h - 1 - i.val

def weight (i : Fin h) (t : ℕ) : Cell h :=
  fun σ => (2 : ℚ) ^ (rev (σ i) * t)

def factor (i : Fin h) (t : ℕ) : Columns h := monomial (t-h) (weight i t)

def frame (A : Set ℕ) (h : ℕ) : Submodule ℚ (Columns h) :=
  Submodule.span ℚ {p | ∃ t : Fin h → ℕ, (∀ i, t i ∈ labels A h) ∧
                         p = ∏ i, factor i (t i)}

/-- A single binomial multiplier. -/
def invariant (A : Set ℕ) (h : ℕ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∀ p ∈ frame A h, (X ^ d + X ^ (d+1)) * p ∈ frame A h

def level (t : Fin h → ℕ) := ∑ i, (t i - h)

def row (t : Fin h → ℕ) : Cell h := ∏ i, weight i (t i)

theorem product (t : Fin h → ℕ) :
    ∏ i, factor i (t i) = monomial (level t) (row t) := by
  let f := fun i : Fin h => t i - h
  have hp (s : Finset (Fin h)) : ∏ i ∈ s, factor i (t i) =
      monomial (∑ i ∈ s, f i) (∏ i ∈ s, weight i (t i)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        rw [prod_insert ha, sum_insert ha, prod_insert ha, ih]
        exact monomial_mul_monomial _ _ _ _
  exact hp univ

theorem mono_scale {n : ℕ} (a : ℚ) (v : Cell h) :
    monomial n (a • v) = a • monomial n v := (Polynomial.smul_monomial _ _ _).symm

def fiber (A : Set ℕ) (h n : ℕ) : Submodule ℚ (Cell h) where
  carrier := {v | monomial n v ∈ frame A h}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change monomial n (x+y) ∈ frame A h
    rw [map_add]
    exact (frame A h).add_mem hx hy
  smul_mem' := by
    intro a v hv
    change monomial n (a • v) ∈ frame A h
    rw [mono_scale]
    exact (frame A h).smul_mem _ hv

variable {A : Set ℕ} {n : ℕ}

theorem mem_fiber {v : Cell h} :
    v ∈ fiber A h n ↔ monomial n v ∈ frame A h := Iff.rfl

theorem row_mem {t : Fin h → ℕ} (ht : ∀ i, t i ∈ labels A h) :
    row t ∈ fiber A h (level t) := by
  rw [mem_fiber, ← product]
  exact Submodule.subset_span ⟨t, ht, rfl⟩

theorem coeff_mem {p : Columns h} (hp : p ∈ frame A h) (n : ℕ) :
    p.coeff n ∈ fiber A h n := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨t, ht, rfl⟩ := hp
    rw [product]
    by_cases e : level t = n
    · subst n
      simpa using row_mem ht
    · simp [coeff_monomial, e]
  | zero => simp
  | add x y _ _ hx hy =>
    rw [coeff_add]
    exact (fiber A h n).add_mem hx hy
  | smul a x _ hx =>
    rw [AddMonoidAlgebra.coeff_smul_apply]
    exact (fiber A h n).smul_mem a hx

end Erdos338.Dilations
