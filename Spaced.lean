import GreedyRows

namespace Erdos338.Overlap
open Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {A : Set ℕ} {h k : ℕ} {R : Multiset ℕ} {P Y : ℕ → Multiset ℕ}
    {I J : Finset ℕ}

/-- Only comparison of individual symbols is used to impose spacing. -/
def spaced (h : ℕ) (P : ℕ → Multiset ℕ) (I : Finset ℕ) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, i < j → ∀ a ∈ P i, ∀ b ∈ P j, h*a < b

def beyond (F : Finset ℕ) (P : ℕ → Multiset ℕ) (I : Finset ℕ) : Prop :=
  ∀ i ∈ I, ∀ a ∈ P i, a ∉ F

theorem Flower.tail (f : Flower A h R P Set.univ) (N : ℕ) :
    ∃ b : ℕ, ∀ i, b ≤ i → ∀ a ∈ P i, N ≤ a := by
  induction N with
  | zero => exact ⟨0,fun _ _ _ _ => Nat.zero_le _⟩
  | succ N ih =>
    obtain ⟨b,t⟩ := ih
    by_cases occ : ∃ j, N ∈ P j
    · obtain ⟨j,s⟩ := occ
      refine ⟨max b (j+1),?_⟩
      intro i v a p
      have lo := t i ((le_max_left _ _).trans v) a p
      have ne : a ≠ N := by
        intro e
        exact f.separate i trivial j trivial (by omega) N (e ▸ p) s
      omega
    refine ⟨b,?_⟩
    intro i v a p
    have := t i v a p
    have ne : a ≠ N := fun e => occ ⟨i,e ▸ p⟩
    omega

/-- An infinite flower has spaced samples of any prescribed size
avoiding any prescribed finite set of petal symbols. -/
theorem Flower.sample (f : Flower A h R P Set.univ) (F : Finset ℕ) (w : ℕ) :
    ∃ I : Finset ℕ, I.card = w ∧ spaced h P I ∧ beyond F P I := by
  induction w with
  | zero => exact ⟨∅,card_empty,by simp [spaced],by simp [beyond]⟩
  | succ w ih =>
    obtain ⟨I,card,dist,out⟩ := ih
    let L := max (F.sup id) (I.sup fun i => h*(P i).sum)
    obtain ⟨b,hi⟩ := f.tail (L+1)
    let z := max b (I.sup id+1)
    have gap (i : ℕ) (p : i ∈ I) : i < z :=
      lt_of_lt_of_le (Nat.lt_succ_of_le (le_sup (f:=id) p)) (le_max_right _ _)
    have far (a : ℕ) (p : a ∈ P z) : L < a := hi z (le_max_left _ _) a p
    have absent : z ∉ I := fun p => lt_irrefl _ (gap _ p)
    refine ⟨insert z I, (card_insert_of_notMem absent).trans (congrArg Nat.succ card),?_,?_⟩
    · intro i p j q l a ha c hc
      rcases mem_insert.mp p with rfl|fi
      · rcases mem_insert.mp q with rfl|fj
        · exact (lt_irrefl _ l).elim
        exact (lt_asymm l (gap _ fj)).elim
      rcases mem_insert.mp q with rfl|fj
      · have sa : h*a ≤ h*(P i).sum := Nat.mul_le_mul_left _ (symbol_le_total ha)
        exact lt_of_le_of_lt (sa.trans ((le_sup (f:=fun i => h*(P i).sum) fi).trans
          (le_max_right _ _))) (far _ hc)
      exact dist i fi j fj l a ha c hc
    intro i p a ha bad
    rcases mem_insert.mp p with rfl|fi
    · exact (far _ ha).not_ge ((le_sup (f:=id) bad).trans (le_max_left _ _))
    exact out i fi a ha bad

theorem spaced_injective (f : Flower A h R P I) (s : spaced h P I) :
    Set.InjOn (mass R P) I := by
  have cmp (i : ℕ) (p : i ∈ I) (j : ℕ) (q : j ∈ I) (l : i < j) :
      mass R P i < mass R P j := by
    obtain ⟨a,ha,top⟩ := has_largest (f.nonempty i p)
    obtain ⟨b,hb⟩ := Multiset.card_pos_iff_exists_mem.mp (f.nonempty j q)
    have le : (P i).sum ≤ (P i).card * a := by
      simpa using total_le_size id (P i) a top
    have small : (P i).card ≤ h := (Nat.le_add_left _ _).trans (f.size i p)
    have lt := lt_of_le_of_lt (le.trans (Nat.mul_le_mul_right _ small))
      ((s i p j q l a ha b hb).trans_le (symbol_le_total hb))
    simpa only [mass,Multiset.sum_add] using Nat.add_lt_add_left lt R.sum
  intro i p j q e
  exact le_antisymm (le_of_not_gt fun l => (cmp j q i p l).ne e.symm)
    (le_of_not_gt fun l => (cmp i p j q l).ne e)

end
end Erdos338.Overlap
