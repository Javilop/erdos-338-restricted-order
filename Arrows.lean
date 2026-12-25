import LexExcess

/-! The two incidence tests use disjointness and containment only, once the primitive
    identities of the alphabet are given. All inputs are bags of labels. -/
namespace Erdos338.Trades
open Multiset

def Veto (u q : Multiset ℕ) (a : ℕ) : Prop :=
  ∀ x ∈ q, a < x → q.count x ≤ 1 ∧ x ∉ u

def First (u p q : Multiset ℕ) : Prop :=
  ∃ a ∈ p, 0 < a ∧ 1 < u.count a ∧ Veto u q a

def Second (u p q : Multiset ℕ) : Prop :=
  (∃ x ∈ q, ∀ y ∈ p, y < x) ∧ Veto u q 0

def Retain (A : Set ℕ) (h : ℕ) (u : Multiset ℕ) : Prop :=
  ∀ p q, Primitive A h p q → p ≤ u → ¬ (First u p q ∨ Second u p q)

theorem exchange {A : Set ℕ} {h : ℕ} {u p q : Multiset ℕ}
    (hu : Word A h u) (hp : Primitive A h p q) (hl : p ≤ u) :
    Word A h (u-p+q) ∧ (u-p+q).sum = u.sum := by
  obtain ⟨_,qw,_,_,_,⟨ce,se⟩,_⟩ := hp
  obtain ⟨hc,he⟩ := totals_sub hl
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x hx
    rcases mem_add.mp hx with hx|hx
    · exact hu.1 _ (mem_of_le (Multiset.sub_le_self _ _) hx)
    · exact qw _ hx
  · rw [card_add,← ce,hc,hu.2]
  · rw [sum_add,← se,he]

theorem no_rise {u p q : Multiset ℕ} {a : ℕ} (h : Veto u q a)
    (x : ℕ) (hx : a < x) : excess (u-p+q) x ≤ excess u x := by
  simp only [excess,ite_eq_right (show x ≠ 0 by omega),count_add,count_sub]
  by_cases hm : x ∈ q
  · have := (h x hm hx).1
    rw [count_eq_zero.mpr (h x hm hx).2]
    omega
  · rw [count_eq_zero.mpr hm]
    omega

theorem first_better {u p q : Multiset ℕ} (dis : Apart p q) (ht : First u p q) :
    Better (u-p+q) u := by
  obtain ⟨a,ap,ha,rep,veto⟩ := ht
  refine .inl ⟨a,?_,no_rise veto⟩
  have hn : a ∉ q := fun h => dis a h ap
  have := count_pos.mpr ap
  simp only [excess,ite_eq_right ha.ne',count_add,count_sub,count_eq_zero.mpr hn]
  omega

theorem second_better {u p q : Multiset ℕ} (ht : Second u p q) :
    Better (u-p+q) u := by
  obtain ⟨⟨x,hx,maxp⟩,veto⟩ := ht
  by_cases e : excess (u-p+q) = excess u
  · have z (y : ℕ) (hy : x ≤ y) : p.count y = 0 :=
      count_eq_zero.mpr fun h => (maxp y h).not_ge hy
    refine .inr ⟨e,x,?_,?_⟩
    · have hq := count_pos.mpr hx
      simp only [counts,count_add,count_sub,z x le_rfl]
      omega
    · intro y hy
      simp only [counts,count_add,count_sub,z y hy.le]
      omega
  · have le (y : ℕ) : excess (u-p+q) y ≤ excess u y := by
      rcases Nat.eq_zero_or_pos y with rfl|hy
      · simp [excess]
      exact no_rise veto y hy
    obtain ⟨a,ha,_⟩ := first_difference (excess_bound _ _) e
    exact .inl ⟨a,lt_of_le_of_ne (le a) ha,fun y _ => le y⟩

end Erdos338.Trades
