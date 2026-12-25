module

public import PetalCore
public import PetalGap

/-! Infinite bad flowers when ordinary and restricted order differ. -/
@[expose] public section
set_option autoImplicit false
namespace Erdos338.Overlap
open Finset

/-- Keep each new petal above the previous total. Its total is also chosen
large enough to separate all equal-length sums of at most 2k rows. -/
theorem bad_flower_gap {A : Set ℕ} {h k : ℕ} (pos : 0 < k)
    (ho : HasOrder A h) (hr : ¬ HasRestrictedOrder A h) :
    ∃ R P, Flower A h R P Set.univ ∧
      (∀ i j, i < j → 2*k * mass R P i < mass R P j) ∧
      ∀ i : ℕ, Exceptional A h (R + P i) := by
  obtain ⟨R,far⟩ := far_petals ho hr
  choose give ok big above using far
  let B : ℕ → ℕ := Nat.rec R.sum (fun _ b => 2*k * (R + give b).sum)
  let P (i : ℕ) := give (B i)
  have init : B 0 = R.sum := rfl
  have nextB (i : ℕ) : B (i+1) = 2*k * mass R P i := rfl
  have large (i : ℕ) : B i < mass R P i := big (B i)
  have below (i : ℕ) : mass R P i ≤ B (i+1) := by
    rw [nextB]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have grow : StrictMono B := strictMono_nat_of_lt_succ fun i => (large i).trans_le (below i)
  have bound (i : ℕ) : R.sum ≤ B i := init.symm.le.trans (grow.monotone (Nat.zero_le i))
  have gap (i j : ℕ) (hij : i < j) : 2*k * mass R P i < mass R P j := by
    rw [← nextB i]
    exact (grow.monotone hij).trans_lt (large j)
  have sep (i j : ℕ) (hij : i < j) (a : ℕ) (p : a ∈ P i) (q : a ∈ P j) : False := by
    have le : a ≤ mass R P i := symbol_le_total (Multiset.mem_add.mpr (.inr p))
    have top := (le.trans (below i)).trans (grow.monotone hij)
    exact top.not_gt (above (B j) a q)
  refine ⟨R,P,?_,gap,fun i => ok (B i)⟩
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact fun a r => (ok 0).allowed a (Multiset.mem_add.mpr (.inl r))
  · exact fun i _ a r => (ok (B i)).allowed a (Multiset.mem_add.mpr (.inr r))
  · intro i _
    rw [← Multiset.card_add]
    exact (ok (B i)).size
  · intro i _
    apply Multiset.card_pos.mpr
    intro empty
    have gt := (bound i).trans_lt (large i)
    simp [mass, empty] at gt
  · exact fun i _ a p r => ((symbol_le_total r).trans (bound i)).not_gt (above (B i) a p)
  intro i _ j _ d a p q
  exact (lt_or_gt_of_ne d).elim (fun h => sep i j h a p q) (fun h => sep j i h a q p)

/-- A single infinite flower works for all finite truncations at the prescribed k. -/
theorem bad_flower {A : Set ℕ} {h k : ℕ} (hk : 2 ≤ k)
    (ho : HasOrder A h) (hr : ¬ HasRestrictedOrder A h) :
    ∃ R P, Flower A h R P Set.univ ∧ Strong (mass R P) k ∧
      ∀ i : ℕ, ¬ ∃ S : Finset ℕ, (∀ a ∈ S, a ∈ A) ∧ S.card ≤ h ∧ ∑ a ∈ S, a = mass R P i := by
  have pos : 0 < k := by omega
  obtain ⟨R,P,f,gap,e⟩ := bad_flower_gap pos ho hr
  exact ⟨R,P,f,strong_of_gap pos gap,fun i => (e i).bad⟩

end Erdos338.Overlap
