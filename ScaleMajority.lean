import DenseOverlap

/-! A complete block containing a strict majority of clean positions. -/
set_option autoImplicit false
namespace Erdos338.Overlap.Scales
open Finset

variable {J B : Finset ℕ} {G : Finset (Finset ℕ)} {k : ℕ}

/-- Swap the exceptional positions with an equally large disjoint subset. -/
theorem move_bad (bs : B ⊆ J) (bc : 2*B.card ≤ J.card) :
    ∃ f : ℕ → ℕ, Function.Injective f ∧ (∀ i ∈ J, f i ∈ J) ∧ ∀ i ∈ B, f i ∉ B := by
  have room : B.card ≤ (J \ B).card := by rw [card_sdiff_of_subset bs]; omega
  obtain ⟨C,c,sz⟩ := le_card_iff_exists_subset_card.mp room
  have away (i : ℕ) (p : i ∈ C) : i ∉ B := (mem_sdiff.mp (c p)).2
  let e := Finset.equivOfCardEq sz.symm
  let f (i : ℕ) :=
    if h : i ∈ B then (e ⟨i,h⟩).val else if g : i ∈ C then (e.symm ⟨i,g⟩).val else i
  have l (i : ℕ) (h : i ∈ B) : f i = (e ⟨i,h⟩).val := dite_eq_left h
  have r (i : ℕ) (h : i ∈ C) : f i = (e.symm ⟨i,h⟩).val := by
    rw [show f i = _ from dite_eq_right (away i h),dite_eq_left h]
  have rest (i : ℕ) (p : i ∉ B) (q : i ∉ C) : f i = i := by simp [f,p,q]
  have inv : Function.Involutive f := by
    intro i
    by_cases h : i ∈ B
    · rw [l i h,r _ (e ⟨i,h⟩).property,e.symm_apply_apply]
    by_cases g : i ∈ C
    · rw [r i g,l _ (e.symm ⟨i,g⟩).property,e.apply_symm_apply]
    rw [rest i h g,rest i h g]
  refine ⟨f,inv.injective,?_,?_⟩
  · intro i p
    by_cases h : i ∈ B
    · rw [l i h]
      exact (mem_sdiff.mp (c (e ⟨i,h⟩).property)).1
    by_cases g : i ∈ C
    · rw [r i g]
      exact bs (e.symm ⟨i,g⟩).property
    rwa [rest i h g]
  intro i p
  rw [l i p]
  exact away _ (e ⟨i,p⟩).property

/-- Among two complete blocks exchanged by the swap, one has at least
k+1 clean positions. Such a pair exists since fewer than half are spoiled. -/
theorem majority_block (hm : width k ≤ J.card) (sub : G ⊆ J.powersetCard k)
    (large : factor k * ((J.powersetCard k) \ G).card < (J.powersetCard k).card)
    (bs : B ⊆ J) (bc : 2*B.card ≤ J.card) :
    ∃ m ∈ J.powersetCard (width k), m.powersetCard k ⊆ G ∧ k+1 ≤ (m \ B).card := by
  obtain ⟨f,inj,into,out⟩ := move_bad bs bc
  let U := spoiled J G k (width k)
  let W := J.powersetCard (width k)
  have few : 2 * U.card < W.card := few_spoiled hm sub large
  have n : ¬ (W \ U).image (image f) ⊆ U := by
    intro h
    have le := card_le_card h
    rw [card_image_of_injective _ (image_injective inj)] at le
    have := card_sdiff_add_card_inter W U
    have := card_le_card (show W ∩ U ⊆ U from inter_subset_right)
    omega
  obtain ⟨M,p,a⟩ := not_subset.mp n
  obtain ⟨m,h,rfl⟩ := mem_image.mp p
  obtain ⟨w,b⟩ := mem_sdiff.mp h
  have full (L : Finset ℕ) (u : L ∈ W) (v : L ∉ U) : L.powersetCard k ⊆ G := by
    intro T t
    by_contra ng
    exact v (mem_biUnion.mpr
      ⟨T,mem_sdiff.mpr ⟨powersetCard_mono (mem_powersetCard.mp u).1 t,ng⟩,
       mem_filter.mpr ⟨u,(mem_powersetCard.mp t).1⟩⟩)
  by_cases good : k+1 ≤ (m \ B).card
  · exact ⟨m,w,full m w b,good⟩
  obtain ⟨s,sz⟩ := mem_powersetCard.mp w
  have image_mem : m.image f ∈ W := mem_powersetCard.mpr
    ⟨image_subset_iff.mpr (fun i r => into i (s r)),(card_image_of_injective _ inj).trans sz⟩
  refine ⟨m.image f,image_mem,full _ image_mem a,?_⟩
  have incl : (m ∩ B).image f ⊆ m.image f \ B := by
    intro i q
    obtain ⟨j,r,rfl⟩ := mem_image.mp q
    obtain ⟨v,u⟩ := mem_inter.mp r
    exact mem_sdiff.mpr ⟨mem_image_of_mem f v,out j u⟩
  have le := card_le_card incl
  rw [card_image_of_injective _ inj] at le
  have := card_sdiff_add_card_inter m B
  unfold width at sz
  omega

end Erdos338.Overlap.Scales
