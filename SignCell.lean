import Rearrange
import Symbols

/-! A common linear functional kills every product with a repeated label. -/
noncomputable section
namespace Erdos338.Dilations
open Finset Polynomial
variable {h n : ℕ} {A : Set ℕ}

def alternating (v : Cell h) : ℚ := ∑ σ, ((Equiv.Perm.sign σ : ℤ) : ℚ) * v σ

def point (h : ℕ) : Cell h := fun σ => if σ = 1 then 1 else 0

theorem point_test (h : ℕ) : alternating (point h) = 1 := by
  simp [alternating, point, mul_ite]

theorem fixed {t : Fin h → ℕ} {i j : Fin h} (e : t i = t j) (σ : Perm h) :
    row t (σ * Equiv.swap i j) = row t σ := by
  let ρ := Equiv.swap i j
  have he (k : Fin h) : t (ρ k) = t k := by
    by_cases h1 : k = i
    · simp [ρ, h1, e]
    by_cases h2 : k = j
    · simp [ρ, h2, e]
    rw [show ρ k = k from Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hw (τ : Perm h) : row t τ = 2 ^ ∑ k, rev (τ k) * t k :=
    row_entry t (Equiv.refl _) τ
  rw [hw, hw]
  congr 1
  conv_rhs => rw [← Equiv.sum_comp ρ (fun k => rev (σ k) * t k)]
  simp only [he]
  rfl

theorem sign_zero {t : Fin h → ℕ} (ht : ¬ Function.Injective t) :
    alternating (row t) = 0 := by
  unfold Function.Injective at ht
  push Not at ht
  obtain ⟨i, j, h1, h2⟩ := ht
  let ρ : Perm h := Equiv.swap i j
  let f := fun σ : Perm h => ((Equiv.Perm.sign σ : ℤ) : ℚ) * row t σ
  have flip (σ : Perm h) : f (σ * ρ) = -f σ := by
    unfold f ρ
    rw [fixed h1, map_mul, Equiv.Perm.sign_swap h2]
    simp
  have hh : ∑ σ, f σ = -∑ σ, f σ := by
    conv_lhs => rw [← Equiv.sum_comp (Equiv.mulRight ρ) f]
    change ∑ σ, f (σ * ρ) = _
    simp only [flip, sum_neg_distrib]
  change ∑ σ, f σ = 0
  linarith

theorem kill (hn : ¬ realized A h n) {p : Columns h} (hp : p ∈ frame A h) :
    alternating (p.coeff n) = 0 := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨t, ht, rfl⟩ := hp
    rw [product]
    by_cases e : level t = n
    · subst n
      simp only [coeff_monomial_same]
      exact sign_zero (fun hi => hn (recover ht hi))
    · simp [coeff_monomial, e, alternating]
  | zero => simp [alternating]
  | add x y _ _ hx hy =>
    rw [coeff_add]
    simpa [alternating, mul_add, sum_add_distrib] using congrArg₂ (· + ·) hx hy
  | smul a x _ hx =>
    rw [AddMonoidAlgebra.coeff_smul_apply]
    have hh := congrArg (a * ·) hx
    simpa [alternating, mul_sum, mul_left_comm] using hh

theorem necessary (hp : point h ∈ fiber A h n) : realized A h n := by
  by_contra hn
  have := kill hn (mem_fiber.mp hp)
  simp [point_test] at this

end Erdos338.Dilations
