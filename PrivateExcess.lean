import OverlapLaw
import PetalGap

namespace Erdos338.Overlap
open Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {A : Set ℕ} {h k : ℕ} {R : Multiset ℕ} {P Y : ℕ → Multiset ℕ}
    {I J : Finset ℕ}

theorem petal_injective (f : Flower A h R P I) (hJ : J ⊆ I) {a : ℕ → ℕ}
    (mem : ∀ i ∈ J, a i ∈ P i) : Set.InjOn a J := by
  intro i hi j hj eq
  by_contra ne
  exact f.separate i (hJ hi) j (hJ hj) ne _ (mem i hi) (eq.symm ▸ (mem j hj))

/-- Few input rows can have small total weight since they have different labels. -/
theorem rare (f : Flower A h R P I) (n : ℕ) :
    (I.filter fun i => ¬n ≤ mass R P i).card ≤ n := by
  let T := I.filter fun i => ¬n ≤ mass R P i
  have inside : T ⊆ I := filter_subset _ _
  have mem (i : ℕ) (hi : i ∈ T) : ∃ a, a ∈ P i := by
    exact Multiset.card_pos_iff_exists_mem.mp (f.nonempty i (inside hi))
  choose! a ha using mem
  have L : Set.MapsTo a T (range n) := by
    intro i hi
    have e : a i ≤ mass R P i :=
      symbol_le_total (Multiset.mem_add.mpr (.inr (ha i hi)))
    exact mem_range.mpr (lt_of_le_of_lt e (lt_of_not_ge (mem_filter.mp hi).2))
  exact (card_le_card_of_injOn _ L (petal_injective f inside ha)).trans (card_range _).le

theorem extra_support (f : Flower A h R P I) (hJ : J ⊆ I) (a : ℕ → ℕ)
    (mem : ∀ i ∈ J, a i ∈ P i) (gain : ∀ i ∈ J, (Y i).count (a i) < (P i).count (a i))
    (alone : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → a i ∉ Y j)
    (e : Finset ℕ) (he : e ∈ J.powersetCard k) : surplus k R P Y e e := by
  obtain ⟨le,sz⟩ := mem_powersetCard.mp he
  refine ⟨e.image a, ?_, ?_⟩
  · rw [card_image_of_injOn ((petal_injective f hJ mem).mono
      (show (e : Set ℕ) ⊆ J from le)), sz]
  intro b hb
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
  rw [sum_eq_single_of_mem i hi (fun j hj ne =>
    Multiset.count_eq_zero.mpr (alone i (le hi) j (le hj) ne.symm))]
  have L : (P i).count (a i) ≤ (R+P i).count (a i) := by
    rw [Multiset.count_add]
    omega
  exact (gain i (le hi)).trans_le (L.trans (single_le_sum
    (f:=fun j => (R+P j).count (a i)) (fun _ _ => Nat.zero_le _) hi))

end
end Erdos338.Overlap
