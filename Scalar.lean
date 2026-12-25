import Invariant
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Degree.Support

/-! The scalar multiplier algebra of the product. -/
noncomputable section
namespace Erdos338.Dilations
open Finset Polynomial
variable {A : Set ℕ} {h : ℕ}

def embed (h : ℕ) := mapRingHom (Pi.constRingHom (Perm h) ℚ)

def multipliers (A : Set ℕ) (h : ℕ) : Subalgebra ℚ ℚ[X] where
  carrier := {P | ∀ p ∈ frame A h, embed h P * p ∈ frame A h}
  mul_mem' := by
    intro P Q hP hQ p hp
    rw [map_mul, mul_assoc]
    exact hP _ (hQ _ hp)
  add_mem' := by
    intro P Q hP hQ p hp
    rw [map_add, add_mul]
    exact (frame A h).add_mem (hP _ hp) (hQ _ hp)
  one_mem' := by
    intro p hp
    simpa
  zero_mem' := by
    intro p _
    simp
  algebraMap_mem' := by
    intro a p hp
    have hh : embed h (algebraMap ℚ ℚ[X] a) * p = a • p := by
      change Polynomial.map _ (C a) * p = _
      rw [map_C]
      apply AddMonoidAlgebra.ext
      ext1 n
      rw [coeff_C_mul, AddMonoidAlgebra.coeff_smul_apply]
      rfl
    rw [hh]
    exact (frame A h).smul_mem _ hp

theorem support_shift {P : ℚ[X]} (hp : P ∈ multipliers A h) {d : ℕ}
    (hd : P.coeff d ≠ 0) : shift A h d := by
  intro n v hv
  have hh := coeff_mem (hp _ (mem_fiber.mp hv)) (d+n)
  rw [coeff_mul_monomial] at hh
  change (P.map (Pi.constRingHom (Perm h) ℚ)).coeff d * v ∈ fiber A h (d+n) at hh
  rw [coeff_map] at hh
  change P.coeff d • v ∈ fiber A h (d+n) at hh
  have := (fiber A h (d+n)).smul_mem (P.coeff d)⁻¹ hh
  rwa [inv_smul_smul₀ hd] at this

theorem monomial_iff (d : ℕ) : X^d ∈ multipliers A h ↔ shift A h d := by
  constructor
  · intro hm
    exact support_shift hm (by simp)
  intro hs p hp
  change (X^d).map (Pi.constRingHom (Perm h) ℚ) * p ∈ frame A h
  rw [Polynomial.map_pow, map_X]
  exact move_all hs hp

theorem supported (P : ℚ[X]) :
    P ∈ multipliers A h ↔ ∀ d ∈ P.support, shift A h d := by
  constructor
  · intro hp d hd
    exact support_shift hp (mem_support_iff.mp hd)
  intro hs
  rw [as_sum_support_C_mul_X_pow P]
  apply Subalgebra.sum_mem
  intro d hd
  exact (multipliers A h).mul_mem ((multipliers A h).algebraMap_mem _) ((monomial_iff _).mpr (hs d hd))

end Erdos338.Dilations
