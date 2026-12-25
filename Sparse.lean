import Colour
import Mathlib.Combinatorics.Additive.Corner.Roth

namespace Erdos338
open Filter Asymptotics
open scoped Classical

/-- Lower asymptotic density at least d, with [0,n) as the counting interval. -/
def Lower (A : Set ℕ) (d : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, (d - ε) * n ≤ ((initial A n).card : ℝ)

/-- No density hypothesis on A is required. -/
theorem low_sparse (A : Set ℕ) {h : ℕ} (hh : 2 ≤ h) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ((initial (Low A h) n).card : ℝ) ≤ ε * n := by
  intro ε hε
  let k := ((h-1 : ℕ) : ℝ)
  have hk : 0 < k := by unfold k; exact_mod_cast (show 0 < h - 1 by omega)
  have hR := isLittleO_iff.mp rothNumberNat_isLittleO_id (div_pos hε hk)
  simp only [RCLike.norm_natCast] at hR
  filter_upwards [hR] with n hn
  calc
    _ ≤ (rothNumberNat n : ℝ) * k := by unfold k; exact_mod_cast low_card A hh n
    _ ≤ (ε / k * n) * k := mul_le_mul_of_nonneg_right hn hk.le
    _ = _ := by rw [mul_right_comm, div_mul_cancel₀ _ hk.ne']

theorem lower_after_removal {A D : Set ℕ} {d : ℝ} {h : ℕ}
    (hh : 2 ≤ h) (hd : Lower A d) (hD : D ⊆ Low A h) : Lower (free A D) d := by
  intro ε hε
  have he : 0 < ε / 2 := half_pos hε
  filter_upwards [hd _ he, low_sparse A hh _ he] with n hlarge hsmall
  have sub : initial A n ⊆ initial (free A D) n ∪ initial (Low A h) n := by
    intro x hx
    obtain ⟨hl, ha⟩ := initial_iff.mp hx
    by_cases h : x ∈ D
    · exact Finset.mem_union_right _ (initial_iff.mpr ⟨hl, hD h⟩)
    · exact Finset.mem_union_left _ (initial_iff.mpr ⟨hl, Set.mem_insert_of_mem _ ha, h⟩)
  have count : ((initial A n).card : ℝ) ≤
      ((initial (free A D) n).card : ℝ) + (initial (Low A h) n).card := by
    exact_mod_cast (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  linarith

theorem Lower.mono {A V : Set ℕ} {d : ℝ} (hd : Lower A d) (hsub : A ⊆ V) : Lower V d := by
  intro ε he
  filter_upwards [hd ε he] with n hn
  apply hn.trans
  have sub : initial A n ⊆ initial V n := by
    intro x hx
    obtain ⟨hl, ha⟩ := initial_iff.mp hx
    exact initial_iff.mpr ⟨hl, hsub ha⟩
  exact_mod_cast Finset.card_le_card sub

end Erdos338
