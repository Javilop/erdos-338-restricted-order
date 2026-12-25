import Truncate

/-! A missing representation rules out at least half the small monomial
    multipliers, irrespective of how much larger the observation window is. -/
noncomputable section
namespace Erdos338.Dilations
open Finset Filter Polynomial
variable {A : Set ℕ} {h N n : ℕ}

theorem reflected {a b : ℕ} (ha : compatible A h N a) (hb : compatible A h N b)
    (hn : a+b < N) : realized A h (a+b) := by
  let B := A ∩ Set.Iio N
  have hz : realized B h 0 := ⟨∅, by simp⟩
  have hh : point h ∈ fiber B h a := by
    simpa using transfer ha (n:=0) (by omega) (full hz (point h))
  obtain ⟨S,hS,hc,he⟩ := necessary (transfer hb hn hh)
  exact ⟨S, fun i hi => (hS i hi).1, hc, he⟩

theorem size_miss (hn : n < N) (hm : ¬ realized A h n) :
    2 * (degrees A h N).card + n + 1 ≤ 2 * N := by
  classical
  let S := degrees A h N
  let D := range N \ S
  have he : D.card + S.card = N := by
    have hh : S ⊆ range N := fun _ hx => mem_range.mpr (mem_degrees.mp hx).1
    rw [show D = range N \ S from rfl, card_sdiff_add_card_eq_card hh, card_range]
  have hc : range (n+1) ⊆ D ∪ D.image (n - ·) := by
    intro i hi
    have hl := mem_range.mp hi
    by_cases h1 : i ∈ S
    · have h2 : n-i ∉ S := by
        intro h2
        apply hm
        have hh := reflected (mem_degrees.mp h1).2 (mem_degrees.mp h2).2 (by omega)
        rwa [Nat.add_sub_of_le (by omega : i ≤ n)] at hh
      exact mem_union_right _ (mem_image.mpr
        ⟨n-i, mem_sdiff.mpr ⟨mem_range.mpr (by omega), h2⟩, by omega⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_range.mpr (by omega), h1⟩)
  have hh := (card_le_card hc).trans (card_union_le _ _)
  have hi : (D.image (n - ·)).card ≤ D.card := card_image_le
  rw [card_range] at hh
  change 2 * S.card + n + 1 ≤ 2*N
  omega

theorem size_hit (hr : HasRestrictedOrder A h) :
    ∃ B, ∀ N, N ≤ (degrees A h N).card + B := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp (large_shifts hr)
  refine ⟨B, fun N => ?_⟩
  have hc : range N ⊆ degrees A h N ∪ range B := by
    intro i hi
    rcases lt_or_ge i B with he|he
    · exact mem_union_right _ (mem_range.mpr he)
    exact mem_union_left _ (mem_degrees.mpr ⟨mem_range.mp hi, finite_shift (hB i he)⟩)
  simpa only [card_range] using (card_le_card hc).trans (card_union_le _ _)

/-- We need just one finite dimension at each doubling. -/
def dyadic (A : Set ℕ) (h : ℕ) : Prop :=
  ∀ᶠ k : ℕ in atTop, 3 * 2^k < 4 * (degrees A h (2^k)).card

theorem dyadic_iff (A : Set ℕ) (h : ℕ) : HasRestrictedOrder A h ↔ dyadic A h := by
  constructor
  · intro hs
    obtain ⟨B, hB⟩ := size_hit hs
    refine eventually_atTop.mpr ⟨4*B, fun k hk => ?_⟩
    have := hB (2^k)
    have hlt : k < 2^k := Nat.lt_two_pow_self
    omega
  · intro hs
    obtain ⟨K,hK⟩ := eventually_atTop.mp hs
    refine eventually_atTop.mpr ⟨2^K, fun n hn => ?_⟩
    let j := Nat.log 2 n
    have h1 : K ≤ j := Nat.le_log_of_pow_le (by decide) hn
    have h2 : n < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide) n
    have h3 : 2^j ≤ n := Nat.pow_log_le_self _ (by have := Nat.two_pow_pos K; omega)
    have h4 := hK (j+1) (by omega)
    change realized A h n
    by_contra hm
    have h5 := size_miss h2 hm
    generalize (degrees A h (2^(j+1))).card = v at h4 h5
    rw [pow_succ] at h4 h5
    omega

theorem dyadic_eq (A : Set ℕ) (ho : ∃ h, HasOrder A h) :
    restrictedOrder A = basisOrder A ↔
      ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧ dyadic A h := by
  rw [eq_order A ho, answer]
  simp_rw [← test_iff, dyadic_iff]

end Erdos338.Dilations
