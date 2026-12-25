import StencilCriterion

namespace Erdos338.Overlap
open Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {A : Set ℕ} {h k : ℕ} {R : Multiset ℕ} {P Y : ℕ → Multiset ℕ}
    {I J : Finset ℕ}

variable {S : ℕ → Finset ℕ} {a : ℕ → ℕ}

theorem few_receivers (sz : ∀ i ∈ I, (S i).card ≤ h) (inj : Set.InjOn a I)
    (i : ℕ) (p : i ∈ I) : (I.filter fun j => a j ∈ S i).card ≤ h := by
  refine le_trans (card_le_card_of_injOn (t:=S i) a ?_ ?_) (sz i p)
  · exact fun _ u => (mem_filter.mp u).2
  exact inj.mono (coe_subset.mpr (filter_subset _ _))

theorem few_senders (ne : I.Nonempty) (sz : ∀ i ∈ I, (S i).card ≤ h)
    (inj : Set.InjOn a I) : ∃ i ∈ I, (I.filter fun j => a i ∈ S j).card ≤ h := by
  apply exists_le_of_sum_le (f:=fun i => (I.filter fun j => a i ∈ S j).card)
    (g:=fun _ => h) ne
  simp only [card_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro i p
  simpa only [card_filter] using few_receivers sz inj i p

/-- Enough rows for a private label at each of w positions.
The set of used labels of a row has size at most h. -/
theorem choose_private (sz : ∀ i ∈ I, (S i).card ≤ h) (inj : Set.InjOn a I)
    (w : ℕ) (wide : (2*h+1)*w ≤ I.card) :
    ∃ B ⊆ I, B.card = w ∧ ∀ i ∈ B, ∀ j ∈ B, i ≠ j → a i ∉ S j := by
  induction w generalizing I with
  | zero => exact ⟨∅,empty_subset _,card_empty,by simp⟩
  | succ w ih =>
    rw [Nat.mul_succ] at wide
    obtain ⟨i,p,b⟩ := few_senders (card_pos.mp (by omega)) sz inj
    let L := I.filter fun j => a i ∈ S j
    let R := I.filter fun j => a j ∈ S i
    let U := insert i (L ∪ R)
    have l : L.card ≤ h := b
    have r : R.card ≤ h := few_receivers sz inj i p
    have u : U.card ≤ 2*h+1 := by
      exact (card_insert_le _ _).trans (by have := card_union_le L R; omega)
    have small : (2*h+1)*w ≤ (I \ U).card := by
      have := card_sdiff_add_card_inter I U
      have := card_le_card (inter_subset_right (s₁:=I) (s₂:=U))
      omega
    obtain ⟨B,sub,card,out⟩ := ih (fun j q => sz j (sdiff_subset q))
      (inj.mono (coe_subset.mpr sdiff_subset)) small
    have inside : B ⊆ I := sub.trans sdiff_subset
    have avoids : ∀ j ∈ B, j ∉ U := fun _ q => (mem_sdiff.mp (sub q)).2
    have missing : i ∉ B := fun q => avoids _ q (mem_insert_self _ _)
    refine ⟨insert i B,insert_subset p inside,(card_insert_of_notMem missing).trans
      (congrArg Nat.succ card),?_⟩
    intro x hx y hy d e
    rcases mem_insert.mp hx with ex|xx
    · subst x
      rcases mem_insert.mp hy with ey|yy
      · exact d ey.symm
      exact avoids y yy (mem_insert_of_mem (mem_union_left R
        (show y ∈ L from mem_filter.mpr ⟨inside yy,e⟩)))
    rcases mem_insert.mp hy with ey|yy
    · subst y
      exact avoids x xx (mem_insert_of_mem (mem_union_right L
        (show x ∈ R from mem_filter.mpr ⟨inside xx,e⟩)))
    exact out x xx y yy d e

end
end Erdos338.Overlap
