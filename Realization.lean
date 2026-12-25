import OverlapLaw
import BadFlower

namespace Erdos338.Overlap
open Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {A : Set ℕ} {h k : ℕ} {R : Multiset ℕ} {P Y : ℕ → Multiset ℕ}
    {I J : Finset ℕ}

theorem low_cost {c : ℕ → Fin h}
    (b : 2 * (∑ i ∈ J, offset Y c i) ≤ J.card) :
    2 * (J.filter (fun i => 0 < offset Y c i)).card ≤ J.card := by
  refine le_trans (Nat.mul_le_mul_left _ ?_) b
  rw [card_filter]
  exact sum_le_sum fun i _ => by split <;> omega

theorem clean_word {c : ℕ → Fin h} {i : ℕ} (e : offset Y c i = 0) : (Y i).Nodup := by
  have E := card_image_le (s:=(Y i).toFinset) (f:=c)
  have V := Multiset.toFinset_card_le (Y i)
  apply Multiset.toFinset_card_eq_card_iff_nodup.mp
  unfold offset at e
  omega

/-- The order criterion only needs one individual realization from the rigid block. -/
theorem one_row {c : ℕ → Fin h} {G : Finset (Finset ℕ)} {φ : Finset ℕ → Finset ℕ}
    (hk : 2 ≤ k) (s : Strong (mass R P) k) (w : OverlapMatch A h k R P I Y J c G φ) :
    ∃ j, ∃ S : Finset ℕ, (∀ a ∈ S, a ∈ A) ∧ S.card ≤ h ∧ ∑ a ∈ S, a = mass R P j := by
  let B := J.filter (fun i => 0 < offset Y c i)
  obtain ⟨i,hi,nn,j,eq⟩ := dense_realize hk J w.length (mass R P)
    (fun i => (Y i).sum) s φ G w.sub w.dense
    (fun e he => (mem_powersetCard.mp (w.into e he)).2)
    w.sums w.injective B (filter_subset _ _) (low_cost w.budget)
  have h0 : offset Y c i = 0 :=
    Nat.eq_zero_of_not_pos fun p => nn (mem_filter.mpr ⟨hi,p⟩)
  let S : Finset ℕ := ⟨Y i, clean_word h0⟩
  refine ⟨j,S,(w.output i hi).1,(w.output i hi).2,?_⟩
  exact (Finset.sum_val S).symm.trans eq.symm

theorem Flower.mono {W V : Set ℕ} (f : Flower A h R P W) (sub : V ⊆ W) :
    Flower A h R P V :=
  ⟨f.root, fun i e => f.petals i (sub e), fun i e => f.size i (sub e),
   fun i e => f.nonempty i (sub e), fun i e => f.outside i (sub e),
   fun i e j d => f.separate i (sub e) j (sub d)⟩

theorem from_overlap (hk : 2 ≤ k) (ho : HasOrder A h) (g : reaches A h k) :
    HasRestrictedOrder A h := by
  by_contra fail
  obtain ⟨R,P,f,s,e⟩ := bad_flower hk ho fail
  obtain ⟨n,hn⟩ := g
  have act (i : ℕ) (_ : i ∈ range n) := no_repair (f.petals i (Set.mem_univ _)) (e i)
  obtain ⟨Y,J,c,G,φ,m⟩ := hn (range n) (by simp) R P (f.mono (Set.subset_univ _)) act
  obtain ⟨j,t⟩ := one_row hk s m
  exact e j t

end
end Erdos338.Overlap
