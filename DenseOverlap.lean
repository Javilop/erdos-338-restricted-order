module

public import Rigidity
public import Petal

/-! A dense matching contains a complete block meeting the prescribed complement. -/
@[expose] public section
set_option autoImplicit false
namespace Erdos338.Overlap
open Finset

def width (k : ℕ) := 2*k+1

def factor (k : ℕ) := 2 * (width k).choose k

variable {J B : Finset ℕ} {G : Finset (Finset ℕ)} {k w : ℕ}

/-- The w-subsets of B and of its complement are disjoint for w positive. -/
theorem half_blocks (p : 0 < w) (bs : B ⊆ J) (bc : 2*B.card ≤ J.card) :
    2 * (B.powersetCard w).card ≤ (J.powersetCard w).card := by
  have cmp : (B.powersetCard w).card ≤ ((J \ B).powersetCard w).card := by
    rw [card_powersetCard, card_powersetCard]
    apply Nat.choose_le_choose
    rw [card_sdiff_of_subset bs]
    omega
  have apart : Disjoint (B.powersetCard w) ((J \ B).powersetCard w) :=
    disjoint_sdiff_self_right.powersetCard_powersetCard_finset (.inl p.ne')
  have bound := card_le_card (union_subset (powersetCard_mono (n:=w) bs)
    (powersetCard_mono (n:=w) (show J \ B ⊆ J from sdiff_subset)))
  rw [card_union_of_disjoint apart] at bound
  omega

/-- All w-subsets spoiled by at least one missing k-subset. -/
def spoiled (J : Finset ℕ) (G : Finset (Finset ℕ)) (k w : ℕ) :=
  ((J.powersetCard k) \ G).biUnion fun e => (J.powersetCard w).filter (e ⊆ ·)

/-- Count extensions of each missing edge, allowing overlap between their families. -/
theorem spoiled_bound (kw : k ≤ w) (sub : G ⊆ J.powersetCard k) :
    (spoiled J G k w).card ≤
      ((J.powersetCard k).card - G.card) * (J.card-k).choose (w-k) := by
  calc
    _ ≤ ∑ e ∈ (J.powersetCard k) \ G, ((J.powersetCard w).filter (e ⊆ ·)).card :=
      card_biUnion_le
    _ = ∑ _e ∈ (J.powersetCard k) \ G, (J.card-k).choose (w-k) := by
      refine sum_congr rfl ?_
      intro e h
      obtain ⟨s,n⟩ := mem_powersetCard.mp (mem_sdiff.mp h).1
      rw [card_filter_powersetCard_subset e J w s (n.le.trans kw),n]
    _ = _ := by rw [sum_const,Nat.nsmul_eq_mul,card_sdiff_of_subset sub]

theorem few_spoiled (hm : width k ≤ J.card) (sub : G ⊆ J.powersetCard k)
    (large : factor k * ((J.powersetCard k) \ G).card < (J.powersetCard k).card) :
    2 * (spoiled J G k (width k)).card < (J.powersetCard (width k)).card := by
  have kw : k ≤ width k := by unfold width; omega
  have pos := Nat.choose_pos (show width k - k ≤ J.card - k by omega)
  rw [card_sdiff_of_subset sub] at large
  apply Nat.lt_of_mul_lt_mul_right (a:=(width k).choose k)
  calc
    _ ≤ 2 * (((J.powersetCard k).card - G.card) * (J.card-k).choose (width k-k)) *
        (width k).choose k :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (spoiled_bound kw sub))
    _ = factor k * ((J.powersetCard k).card - G.card) * (J.card-k).choose (width k-k) := by
      unfold factor
      ac_rfl
    _ < (J.powersetCard k).card * (J.card-k).choose (width k-k) :=
      Nat.mul_lt_mul_of_pos_right large pos
    _ = _ := by rw [card_powersetCard,card_powersetCard,Nat.choose_mul kw]

/-- More than half the blocks are complete, but at most half can lie inside B. -/
theorem complete_block (hm : width k ≤ J.card) (sub : G ⊆ J.powersetCard k)
    (large : factor k * ((J.powersetCard k) \ G).card < (J.powersetCard k).card)
    (bs : B ⊆ J) (bc : 2*B.card ≤ J.card) :
    ∃ m ∈ J.powersetCard (width k), m.powersetCard k ⊆ G ∧ ¬ m ⊆ B := by
  have a := half_blocks (w:=width k) (by unfold width; omega) bs bc
  have b := few_spoiled hm sub large
  have n : ¬ J.powersetCard (width k) ⊆ B.powersetCard (width k) ∪ spoiled J G k (width k) := by
    intro h
    have := (card_le_card h).trans (card_union_le _ _)
    omega
  obtain ⟨m,e,out⟩ := not_subset.mp n
  obtain ⟨s,sz⟩ := mem_powersetCard.mp e
  refine ⟨m,e,?_,fun u => out (mem_union_left _ (mem_powersetCard.mpr ⟨u,sz⟩))⟩
  intro t p
  by_contra ng
  have bad : t ∈ J.powersetCard k \ G := mem_sdiff.mpr ⟨powersetCard_mono s p,ng⟩
  exact out (mem_union_right _ (mem_biUnion.mpr
    ⟨t,bad,mem_filter.mpr ⟨e,(mem_powersetCard.mp p).1⟩⟩))

/-- The selected complete block has width 2k+1, so rigidity applies to every
one of its positions, in particular to one outside the exceptional set B. -/
theorem dense_realize {k : ℕ} (hk : 2 ≤ k) (J : Finset ℕ) (hm : width k ≤ J.card)
    (x t : ℕ → ℕ) (sid : Strong x k) (φ : Finset ℕ → Finset ℕ) (G : Finset (Finset ℕ))
    (sub : G ⊆ J.powersetCard k)
    (large : factor k * ((J.powersetCard k) \ G).card < (J.powersetCard k).card)
    (size : ∀ e ∈ G, (φ e).card = k)
    (wt : ∀ e ∈ G, (∑ i ∈ φ e, x i) = ∑ j ∈ e, t j)
    (inj : Set.InjOn φ (G : Set (Finset ℕ)))
    (B : Finset ℕ) (bs : B ⊆ J) (bc : 2*B.card ≤ J.card) :
    ∃ i ∈ J, i ∉ B ∧ ∃ j, x j = t i := by
  obtain ⟨m,e,all,notAll⟩ := complete_block hm sub large bs bc
  obtain ⟨s,sz⟩ := mem_powersetCard.mp e
  obtain ⟨i,p,out⟩ := not_subset.mp notAll
  exact ⟨i,s p,out,rigid hk m sz.ge x t sid φ (fun a h => size a (all h))
    (fun a h => wt a (all h)) (inj.mono (coe_subset.mpr all)) i p⟩

end Erdos338.Overlap
