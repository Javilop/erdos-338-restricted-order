import RestrictedRoot

namespace Erdos338.Overlap
open Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {A : Set ℕ} {h k : ℕ} {R : Multiset ℕ} {P Y : ℕ → Multiset ℕ}
    {I J : Finset ℕ}

def expense (h : ℕ) := (h * 2) ^ (h+1)

theorem slots (s : Finset ℕ) (pc : 0 < h) (hs : s.card ≤ h) :
    ∃ c : ℕ → Fin h, Set.InjOn c (s : Set ℕ) := by
  let c (a : ℕ) : Fin h :=
    if ha : a ∈ s then Fin.castLE hs (s.equivFin ⟨a,ha⟩) else ⟨0,pc⟩
  refine ⟨c,?_⟩
  intro a ha b hb he
  have ea : a ∈ s := ha
  have eb : b ∈ s := hb
  simp only [c, dite_eq_left ea, dite_eq_left eb] at he
  exact congrArg Subtype.val (s.equivFin.injective (Fin.castLE_injective hs he))

/-- A common h-colouring and a private occurrence for a positive fraction of the rows. -/
theorem joint_slots (I : Finset ℕ) (pc : 0 < h) (S : ℕ → Finset ℕ)
    (a : ℕ → ℕ) (hs : ∀ i ∈ I, (S i).card ≤ h)
    (ha : Set.InjOn a I) :
    ∃ c : ℕ → Fin h, ∃ J ⊆ I, I.card ≤ J.card * expense h ∧
      (∀ i ∈ J, Set.InjOn c (S i : Set ℕ)) ∧
      ∀ i ∈ J, ∀ j ∈ J, i ≠ j → a i ∉ S j := by
  let : Nonempty (Fin h) := ⟨⟨0,pc⟩⟩
  choose! g hg using fun i hi => slots (S i) pc (hs i hi)
  let D := fun i => insert (a i) (S i)
  let f (i u : ℕ) : Fin h × Bool := (g i u,decide (u = a i))
  have hd : ∀ i ∈ I, (D i).card ≤ h+1 :=
    fun i hi => (card_insert_le _ _).trans (Nat.add_le_add_right (hs i hi) _)
  obtain ⟨c,J,sub,size,ok⟩ := common_assignment D f hd
  refine ⟨fun u => (c u).1, J,sub,?_,?_,?_⟩
  · simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,expense] using size
  · intro i hi x hx y hy he
    have X := ok i hi x (mem_insert_of_mem hx)
    have Y := ok i hi y (mem_insert_of_mem hy)
    exact hg i (sub hi) hx hy ((congrArg Prod.fst X).symm.trans
      (he.trans (congrArg Prod.fst Y)))
  · intro i hi j hj ne mem
    have e := (ok i hi (a i) (mem_insert_self _ _)).symm.trans
      (ok j hj (a i) (mem_insert_of_mem mem))
    have same := congrArg Prod.snd e
    simp [f] at same
    exact ne (ha (sub hi) (sub hj) same)

end
end Erdos338.Overlap
