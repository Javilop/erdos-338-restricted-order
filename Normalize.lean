import Rearrange
import Symbols
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Algebra.Rat

/-! After division by the smallest power of two, the matrix of the permuted rows
    reduces to the identity modulo two. In particular every rational vector occurs. -/
noncomputable section
namespace Erdos338.Dilations
open Finset Matrix
variable {h : ℕ}

def integral (t : Fin h → ℕ) : Matrix (Perm h) (Perm h) ℤ :=
  Matrix.of fun σ τ => 2 ^ (cost t σ τ - baseCost t)

def normalized (t : Fin h → ℕ) : Matrix (Perm h) (Perm h) ℚ :=
  (Int.castRingHom ℚ).mapMatrix (integral t)

theorem odd_det {t : Fin h → ℕ} (ht : StrictMono t) : (integral t).det ≠ 0 := by
  let f := Int.castRingHom (ZMod 2)
  have he : f.mapMatrix (integral t) = 1 := by
    ext σ τ
    change f (2 ^ (cost t σ τ - baseCost t)) = (1 : Matrix _ _ (ZMod 2)) σ τ
    rw [Matrix.one_apply]
    by_cases hστ : σ = τ
    · subst τ
      simp [cost_diag]
    · have hpos := Nat.sub_pos_of_lt (cost_off ht hστ)
      have hzero : f 2 = 0 := by decide
      rw [map_pow, hzero, zero_pow hpos.ne', ite_eq_right hστ]
  intro hz
  have hh := f.map_det (integral t)
  rw [hz, map_zero, he, det_one] at hh
  exact zero_ne_one hh

theorem unit_det {t : Fin h → ℕ} (ht : StrictMono t) :
    IsUnit (normalized t).det := by
  rw [normalized, ← RingHom.map_det, isUnit_iff_ne_zero]
  change ((integral t).det : ℚ) ≠ 0
  exact_mod_cast odd_det ht

theorem norm_entry {t : Fin h → ℕ} (ht : StrictMono t) (σ : Perm h) :
    normalized t σ = ((2 : ℚ) ^ baseCost t)⁻¹ • row (t ∘ σ) := by
  ext τ
  change (Int.castRingHom ℚ) ((2 : ℤ) ^ (cost t σ τ - baseCost t)) =
    ((2 : ℚ) ^ baseCost t)⁻¹ * row (t ∘ σ) τ
  have hle : baseCost t ≤ cost t σ τ := by
    by_cases he : σ = τ
    · rw [he, cost_diag]
    exact (cost_off ht he).le
  rw [row_entry, map_pow, ← inv_mul_cancel_left₀ (show (2 : ℚ) ^ baseCost t ≠ 0 by simp)
    ((Int.castRingHom ℚ) 2 ^ (cost t σ τ - baseCost t))]
  simp only [map_ofNat, ← pow_add, Nat.add_sub_of_le hle]

theorem full {A : Set ℕ} {n : ℕ} (hn : realized A h n) (v : Cell h) :
    v ∈ fiber A h n := by
  obtain ⟨t, ht, ho, rfl⟩ := ordered hn
  let M := normalized t
  let u := v ᵥ* M⁻¹
  have he : u ᵥ* M = v := by
    rw [show u = v ᵥ* M⁻¹ from rfl, vecMul_vecMul, nonsing_inv_mul _ (unit_det ho),
      vecMul_one]
  rw [← he, vecMul_eq_sum]
  apply Submodule.sum_mem
  intro σ _
  apply Submodule.smul_mem
  unfold M
  rw [norm_entry ho]
  apply Submodule.smul_mem
  rw [← level_perm t σ]
  exact row_mem (fun i => ht (σ i))

end Erdos338.Dilations
