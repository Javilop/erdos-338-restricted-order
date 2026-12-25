import ScaleOverflow

/-! Find a clean base avoiding the highest scale, then apply the local overload. -/
set_option autoImplicit false
namespace Erdos338.Overlap.Scales
open Finset

variable {I m B : Finset ℕ} {k : ℕ} {d t : ℕ → ℕ} {φ : Finset ℕ → Finset ℕ}
    {A : Set ℕ} {Y : ℕ → Multiset ℕ}

theorem geometric (r : ℕ) : (∑ i ∈ range r, 3*4^i) + 1 = 4^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, Nat.pow_succ]
    omega

theorem below_dial {F : Finset ℕ} (inc : StrictMono d) (low : ∀ i ∈ F, d i < I.sup d) :
    4 * (∑ i ∈ F, weight d i) < dial I d := by
  have within : F.image d ⊆ range (I.sup d) := by
    intro x h
    obtain ⟨i,p,rfl⟩ := mem_image.mp h
    exact mem_range.mpr (low i p)
  have cmp : (∑ i ∈ F.image d, 3*4^i) ≤ ∑ i ∈ range (I.sup d), 3*4^i :=
    sum_le_sum_of_subset_of_nonneg within (fun _ _ _ => Nat.zero_le _)
  rw [sum_image inc.injective.injOn] at cmp
  have := geometric (I.sup d)
  unfold weight dial
  omega

/-- Among k+1 clean points, one can pick k whose label set avoids the top
scale. If it occurs initially, remove its owner and insert the spare point. -/
theorem ResidueBlock.low_group (R : ResidueBlock I m k d t φ)
    (pos : 0 < k) (hm : 2*k+1 ≤ m.card) (many : k+1 ≤ (m \ B).card) :
    ∃ E ∈ m.powersetCard k, E ⊆ m \ B ∧ ∀ j ∈ φ E, d j < I.sup d := by
  obtain ⟨E,c,sz⟩ := le_card_iff_exists_subset_card.mp (show k ≤ (m \ B).card by omega)
  have e := mem_powersetCard.mpr ⟨c.trans sdiff_subset,sz⟩
  by_cases low : ∀ j ∈ φ E, d j < I.sup d
  · exact ⟨E,e,c,low⟩
  push Not at low
  obtain ⟨j,h,top⟩ := low
  obtain ⟨z,p,out⟩ := not_subset.mp (show ¬m \ B ⊆ E by
    intro bad
    have := card_le_card bad
    omega)
  have q := mem_sdiff.mpr ⟨(mem_sdiff.mp p).1,out⟩
  obtain ⟨f,u,a⟩ := R.labelling e q pos hm
  obtain ⟨i,r,rfl⟩ := mem_image.mp (a.base.symm ▸ h : j ∈ E.image f)
  have t := replaceAt_mem e r q
  have excluded : f i ∉ φ (replaceAt E i z) := by
    rw [← a.move i r]
    intro bad
    rcases mem_insert.mp bad with b|b
    · exact a.fresh (b ▸ h)
    obtain ⟨y,v,yx⟩ := mem_image.mp b
    exact (mem_erase.mp v).1 (a.one (mem_of_mem_erase v) r yx)
  refine ⟨_,t,insert_subset p ((erase_subset _ _).trans c),?_⟩
  intro b g
  have le : d b ≤ I.sup d := le_sup ((mem_powersetCard.mp (R.into _ t)).1 g)
  have ne : d b ≠ d (f i) := fun v => excluded (R.inc.injective v ▸ g)
  have hi : d (f i) ≤ I.sup d := le_sup ((mem_powersetCard.mp (R.into _ e)).1 h)
  exact lt_of_le_of_ne le (fun v => ne (v.trans (le_antisymm top hi)))

/-- A complete block with a clean majority already forces an entire group
to exceed its assigned total by at least the modulus. -/
theorem block_overload (ok : Aligned A) (power : ∀ i ∈ I, 4^(d i) ∈ A)
    (R : ResidueBlock I m k d (fun i => (Y i).sum) φ)
    (pos : 0 < k) (hm : 2*k+1 ≤ m.card) (many : k+1 ≤ (m \ B).card)
    (clean : ∀ i ∈ m \ B, (∀ a ∈ Y i, a ∈ A) ∧ (Y i).Nodup ∧ (Y i).card ≤ 4) :
    ∃ E ∈ m.powersetCard k, E ⊆ m \ B ∧ 4 * (∑ j ∈ φ E, weight d j) < dial I d ∧
      (∑ j ∈ φ E, weight d j) + dial I d ≤ ∑ j ∈ E, (Y j).sum := by
  obtain ⟨E,e,c,low⟩ := R.low_group pos hm many
  have small := below_dial R.inc low
  refine ⟨E,e,c,small,?_⟩
  obtain ⟨s,sz⟩ := mem_powersetCard.mp e
  obtain ⟨z,q⟩ := card_pos.mp
    (show 0 < (m \ E).card by rw [card_sdiff_of_subset s,sz]; omega)
  obtain ⟨f,u,a⟩ := R.labelling e q pos hm
  let d' := fun i => d (f i)
  have val (F : Finset ℕ) (p : F ⊆ E) :
      (∑ i ∈ F.image f, weight d i) = ∑ i ∈ F, weight d' i :=
    sum_image (a.one.mono (coe_subset.mpr p))
  have same : (∑ j ∈ φ E, weight d j) = ∑ i ∈ E, weight d' i := by
    rw [← a.base,val E Subset.rfl]
  have at_i (i : ℕ) (p : i ∈ E) : f i ∈ φ E := a.base ▸ mem_image_of_mem f p
  have base := (R.test E e).symm
  rw [same] at small base ⊢
  refine group_overload (u:=weight d u) (v:=(Y z).sum) ok Y
    (card_pos.mp (sz.symm ▸ pos)) (fun i p => (low _ (at_i i p)).le) small
    (fun i p => power _ ((mem_powersetCard.mp (R.into E e)).1 (at_i i p)))
    (fun i p => clean i (c p)) base ?_
  intro i p
  have shift := (R.test _ (replaceAt_mem e p q)).symm
  have fresh : u ∉ (E.erase i).image f := fun t => a.fresh
    (a.base ▸ image_mono f (erase_subset _ _) t)
  have out : z ∉ E.erase i := fun t => (mem_sdiff.mp q).2 (mem_of_mem_erase t)
  rw [← a.move i p,replaceAt,sum_insert out,sum_insert fresh,
    val _ (erase_subset _ _),add_comm _ (∑ j ∈ E.erase i, (Y j).sum),
    add_comm _ (∑ j ∈ E.erase i, weight d' j)] at shift
  exact shift

end Erdos338.Overlap.Scales
