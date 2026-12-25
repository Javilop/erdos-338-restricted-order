import PrivateExcess

namespace Erdos338.Overlap
open Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {A : Set ℕ} {h k : ℕ} {R : Multiset ℕ} {P Y : ℕ → Multiset ℕ}
    {I J : Finset ℕ}

/-- Simultaneous zero-cost witnesses. Every tested aggregate has positive
    support at least k. The definitions do not ask for a row correspondence. -/
theorem fill (f : Flower A h R P I) (hc : 0 < h) {B : Finset ℕ}
    (bi : B ⊆ I) (act : ∀ i ∈ B, active A h R (P i))
    (rows : ∀ i ∈ B, ∃ S : Finset ℕ, (∀ a ∈ S, a ∈ A) ∧ S.card ≤ h ∧
      ∑ a ∈ S, a = mass R P i) (half : I.card ≤ 2*B.card)
    (wide : width k * expense h ≤ B.card) :
    ∃ Y J c φ, OverlapMatch A h k R P I Y J c (J.powersetCard k) φ ∧
      (∑ i ∈ J, offset Y c i) = 0 := by
  choose! S mem size wt using rows
  have eq (i : ℕ) (hi : i ∈ B) : (S i).val.sum = (R + P i).sum :=
    (Finset.sum_val _).trans (wt i hi)
  choose! a belongs gain using
    fun i hi => private_label (act i hi) (mem i hi) (size i hi) (eq i hi)
  obtain ⟨c,J,jb,count,col,alone⟩ :=
    joint_slots B hc S a size (petal_injective f bi belongs)
  let Y := fun i => (S i).val
  have length : width k ≤ J.card := by
    refine Nat.le_of_mul_le_mul_right (wide.trans count) ?_
    exact pow_pos (Nat.mul_pos hc (by decide)) _
  have sub : J ⊆ I := jb.trans bi
  have cost : (∑ i ∈ J, offset Y c i) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    unfold offset Y
    rw [val_toFinset, card_image_of_injOn (col i hi), card_val, Nat.sub_self]
  refine ⟨Y,J,c,id,?_,cost⟩
  refine ⟨length,half.trans (Nat.mul_le_mul_left _ count),?_,?_,Subset.rfl,?_,?_,?_,?_,?_⟩
  · intro i hi
    exact ⟨mem i (jb hi), size i (jb hi)⟩
  · rw [cost]
    simp
  · simpa only [sdiff_self, bot_eq_empty, card_empty, Nat.mul_zero, card_powersetCard] using
      (Nat.choose_pos (show k ≤ J.card by unfold width at length; omega))
  · intro e he
    exact mem_powersetCard.mpr ⟨(mem_powersetCard.mp he).1.trans sub,
      (mem_powersetCard.mp he).2⟩
  · exact fun _ _ _ _ h' => h'
  · exact extra_support f sub a (fun i hi => belongs i (jb hi))
      (fun i hi => gain i (jb hi)) alone
  · intro e he
    exact sum_congr rfl fun i hi => (eq i (jb ((mem_powersetCard.mp he).1 hi))).symm

theorem full_overlap (restricted : HasRestrictedOrder A h) (pc : 0 < h) (k : ℕ) :
    perfect A h k := by
  obtain ⟨n,row⟩ := Filter.eventually_atTop.mp restricted
  refine ⟨2 * (n + width k * expense h), ?_⟩
  intro I size R P f act
  let B := I.filter (fun i => n ≤ mass R P i)
  have st : B ⊆ I := filter_subset _ _
  have near := rare f n
  have plus : B.card + (I.filter fun i => ¬n ≤ mass R P i).card = I.card :=
    card_filter_add_card_filter_not _
  exact fill f pc st (fun i hi => act i (st hi)) (fun i hi => row _ (mem_filter.mp hi).2)
    (by omega) (by omega)

end
end Erdos338.Overlap
