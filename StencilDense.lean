import StencilTest
import StencilUniform

/-! A linear bound for the fraction of unrepresented positions in an exact matching. -/
set_option autoImplicit false
namespace Erdos338.Overlap.Stencil
open Finset

open Equiv

variable {k z : ℕ} {G T : Finset (Finset ℕ)} {A B J : Finset ℕ}
    {x t : ℕ → ℕ} {φ : Finset ℕ → Finset ℕ}

theorem Patch.pull (R : Patch G k x t φ) (σ : Perm ℕ)
    (inside : ∀ a ∈ T, a.image σ ∈ G) :
    Patch T k x (t ∘ σ) (fun a => φ (a.image σ)) := by
  refine ⟨R.sid,fun a p => R.size _ (inside a p),?_,?_⟩
  · intro a p
    rw [R.wt _ (inside a p), sum_image σ.injective.injOn]
    rfl
  intro a p b q h
  exact image_injective σ.injective (R.inj (inside a p) (inside b q) h)

/-- Every way of placing the marked point inside A misses at least
one test group. Count these placements with multiplicity. -/
theorem coverage (s : A ⊆ J) (p : z ∈ J) (sub : T ⊆ J.powersetCard k)
    (hit : ∀ σ : Perm ↥J, shift σ z ∈ A → ∃ a ∈ T, a.image (shift σ) ∉ G) :
    A.card * (J.powersetCard k).card ≤ T.card * ((J.powersetCard k) \ G).card * J.card := by
  let H := J.powersetCard k \ G
  let Ω := (univ : Finset (Perm ↥J))
  let V := Ω.filter (fun σ => shift σ z ∈ A)
  let W (a : Finset ℕ) := Ω.filter (fun σ => a.image (shift σ) ∈ H)
  have incl : V ⊆ T.biUnion W := by
    intro σ h
    obtain ⟨a,u,r⟩ := hit σ (mem_filter.mp h).2
    exact mem_biUnion.mpr ⟨a,u,mem_filter.mpr
      ⟨mem_univ _,mem_sdiff.mpr ⟨shift_layer σ (sub u),r⟩⟩⟩
  have cmp := (card_le_card incl).trans card_biUnion_le
  have a : V.card * J.card = A.card * Ω.card := uniform_point p s
  have b (e : Finset ℕ) (u : e ∈ T) :
      (W e).card * (J.powersetCard k).card = H.card * Ω.card :=
    uniform_group (sub u) sdiff_subset
  have big : 0 < Ω.card := card_pos.mpr ⟨1,mem_univ _⟩
  apply Nat.le_of_mul_le_mul_right _ big
  calc
    _ = V.card * (J.powersetCard k).card * J.card := by
      rw [mul_right_comm A.card,← a,mul_right_comm]
    _ ≤ (∑ e ∈ T, (W e).card) * (J.powersetCard k).card * J.card :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ cmp)
    _ = (∑ _e ∈ T, H.card * Ω.card) * J.card := by
      rw [sum_mul,sum_congr rfl b]
    _ = _ := by
      rw [sum_const,Nat.nsmul_eq_mul]
      change _ = T.card * H.card * J.card * Ω.card
      ac_rfl

/-- The fraction of positions missing from the input weights is at most
5k times the fraction of missing groups, with no penalty for unused labels. -/
theorem missing_fraction (pos : 0 < k) (hm : width k ≤ J.card) (R : Patch G k x t φ)
    (s : A ⊆ J) (bad : ∀ i ∈ A, ∀ e ∈ G, ∀ u ∈ φ e, x u ≠ t i) :
    A.card * (J.powersetCard k).card ≤ 5*k * ((J.powersetCard k) \ G).card * J.card := by
  obtain ⟨z,p⟩ := card_pos.mp (show 0 < J.card by unfold width at hm; omega)
  obtain ⟨T,sub,bound,test⟩ := template pos hm p
  refine le_trans (coverage s p sub ?_) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ bound))
  intro σ e
  by_contra! h
  obtain ⟨a,r,u,v,d⟩ := test (R.pull (shift σ) h)
  exact bad _ e _ (h a r) u v d

/-- In particular, with at most half the positions exceptional, a
missing fraction strictly below 1/(10k) forces a good coincidence. -/
theorem realize (pos : 0 < k) (hm : width k ≤ J.card) (R : Patch G k x t φ)
    (bs : B ⊆ J) (bc : 2*B.card ≤ J.card)
    (large : 10*k * ((J.powersetCard k) \ G).card < (J.powersetCard k).card) :
    ∃ i ∈ J, i ∉ B ∧ ∃ e ∈ G, ∃ u ∈ φ e, x u = t i := by
  by_contra! bad
  have b := missing_fraction pos hm R (show J \ B ⊆ J from sdiff_subset)
    (fun i a => bad i (mem_sdiff.mp a).1 (mem_sdiff.mp a).2)
  have h : J.card ≤ 2*(J \ B).card := by rw [card_sdiff_of_subset bs]; omega
  have j : 0 < J.card := by unfold width at hm; omega
  apply (Nat.mul_lt_mul_of_pos_right large j).not_ge
  calc
    _ = J.card * (J.powersetCard k).card := mul_comm _ _
    _ ≤ 2*(J \ B).card * (J.powersetCard k).card := Nat.mul_le_mul_right _ h
    _ = 2*((J \ B).card * (J.powersetCard k).card) := mul_assoc _ _ _
    _ ≤ _ := (Nat.mul_le_mul_left 2 b).trans (by
      rw [← mul_assoc,← mul_assoc,← mul_assoc]
      exact le_rfl)

end Erdos338.Overlap.Stencil
