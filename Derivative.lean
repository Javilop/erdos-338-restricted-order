import Scalar

/-! Characterization by one nonconstant multiplier and its derivative.
    The predicate below refers only to the algebra, with no tail parameter. -/
noncomputable section
namespace Erdos338.Dilations
open Finset Polynomial
variable {A : Set ℕ} {h : ℕ}

def differential (A : Set ℕ) (h : ℕ) : Prop :=
  ∃ P ∈ multipliers A h, 0 < P.natDegree ∧ derivative P ∈ multipliers A h

theorem derivative_support {P : ℚ[X]} (hp : P ∈ multipliers A h) (hd : 0 < P.natDegree)
    (ht : derivative P ∈ multipliers A h) :
    shift A h (P.natDegree - 1) ∧ shift A h P.natDegree := by
  have hn : P.coeff P.natDegree ≠ 0 :=
    leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hd)
  refine ⟨support_shift ht ?_, support_shift hp hn⟩
  rw [coeff_derivative, Nat.sub_add_cancel hd]
  refine mul_ne_zero hn ?_
  exact_mod_cast Nat.succ_ne_zero (P.natDegree - 1)

theorem powers {d : ℕ} (ht : shift A h d) (hs : shift A h (d+1)) :
    differential A h := by
  refine ⟨X^(d+1), (monomial_iff _).mpr hs, by simp, ?_⟩
  rw [derivative_X_pow_succ]
  exact (multipliers A h).mul_mem ((multipliers A h).algebraMap_mem _) ((monomial_iff _).mpr ht)

theorem differential_iff (A : Set ℕ) (h : ℕ) :
    HasRestrictedOrder A h ↔ differential A h := by
  constructor
  · intro hs
    obtain ⟨d, _, ht⟩ := stable (contains hs)
    exact (moves d).mp ht |>.elim powers
  rintro ⟨P, hp, hd, ht⟩
  obtain ⟨hl, hr⟩ := derivative_support hp hd ht
  apply sufficient
  rcases Nat.eq_zero_or_pos (P.natDegree - 1) with hz|hh
  · rw [show P.natDegree = 1 by omega] at hr
    exact ⟨1, Nat.one_pos, (moves 1).mpr ⟨hr, shift_add hr hr⟩⟩
  exact ⟨_, hh, (moves _).mpr ⟨hl, by rwa [Nat.sub_add_cancel hd]⟩⟩

theorem differential_eq (A : Set ℕ) (ho : ∃ h, HasOrder A h) :
    restrictedOrder A = basisOrder A ↔
      ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧ differential A h := by
  rw [eq_order A ho, answer]
  simp_rw [← test_iff, differential_iff]

end Erdos338.Dilations
