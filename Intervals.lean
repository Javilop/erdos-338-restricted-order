import Primitive
/-!
At vertex a the request is a multiset contained in the context. The veto
is a set of higher labels disjoint from it. Neither clause refers to the
sum of the context. Right-hand labels below a may repeat without limit.
-/
namespace Erdos338.Trades
open Multiset

def pair (a : ℕ) : Multiset ℕ := a ::ₘ a ::ₘ 0

def Covers (A : Set ℕ) (h a : ℕ) (c : Multiset ℕ) : Prop :=
  ∃ p q, Primitive A h p q ∧ a ∈ p ∧ p - pair a ≤ c ∧
    ∀ x ∈ q, a < x → q.count x ≤ 1 ∧ x ∉ c

def Rule (A : Set ℕ) (h : ℕ) : Prop :=
  ∃ N : ℕ, ∀ a ∈ A, 0 < a → ∀ c : Multiset ℕ, c.card + 2 = h →
    (∀ x ∈ c, x ∈ alphabet A) → (N ≤ a ∨ ∃ x ∈ c, N ≤ x) → Covers A h a c

def Above (u : Multiset ℕ) (a : ℕ) : Prop := ∀ x, a < x → u.count x ≤ 1

theorem req {a : ℕ} {p c : Multiset ℕ} : p - pair a ≤ c ↔ p ≤ pair a + c := by
  simp only [le_iff_count, count_sub, count_add]
  exact forall_congr' fun x => by omega

theorem pair_count (a : ℕ) : (pair a).count a = 2 := by simp [pair]

theorem pair_other {x a : ℕ} (h : x ≠ a) : (pair a).count x = 0 := by
  exact count_eq_zero.mpr (by simp [pair,h])

theorem accepts {A : Set ℕ} {h a : ℕ} {c v : Multiset ℕ}
    (hu : Word A h (pair a + c)) (hv : Word A h v)
    (e : (pair a+c).sum = v.sum) (ha : 0 < a) (hs : Above v 0) : Covers A h a c := by
  have lt : v.count a < (pair a+c).count a := by
    rw [count_add,pair_count]
    have := hs a ha
    omega
  obtain ⟨p,q,hp,ap,pl,ql⟩ := split hu hv e lt
  refine ⟨p,q,hp,ap,req.mpr pl,?_⟩
  intro x hx ax
  have le := hs x (ha.trans ax)
  refine ⟨(count_le_of_le x (ql.trans (Multiset.sub_le_self _ _))).trans le,?_⟩
  have g := mem_sub.mp (mem_of_le ql hx)
  rw [count_add] at g
  exact count_eq_zero.mp (by omega)

theorem advance {A : Set ℕ} {h a : ℕ} {c : Multiset ℕ}
    (hu : Word A h (pair a+c)) (hhi : Above (pair a+c) a)
    (rule : Covers A h a c) :
    ∃ v, Word A h v ∧ v.sum = (pair a+c).sum ∧ Above v a ∧
      v.count a < (pair a+c).count a := by
  obtain ⟨p,q,⟨_,qw,_,_,dis,⟨ce,se⟩,_⟩,ap,pl,avoid⟩ := rule
  let u := pair a + c
  have pu : p ≤ u := req.mp pl
  obtain ⟨hc,he⟩ := totals_sub pu
  refine ⟨u - p + q,⟨?_,?_⟩,?_,?_,?_⟩
  · intro x hx
    rcases mem_add.mp hx with hx|hx
    · exact hu.1 _ (mem_of_le (Multiset.sub_le_self _ _) hx)
    · exact qw _ hx
  · rw [card_add, ← ce, hc]
    exact hu.2
  · rw [sum_add, ← se, he]
  · intro x hx
    rw [count_add,count_sub]
    by_cases h : x ∈ q
    · obtain ⟨one,no⟩ := avoid x h hx
      have z : u.count x = 0 := by
        rw [show u = pair a + c from rfl, count_add, pair_other hx.ne', count_eq_zero.mpr no]
      omega
    · have hhigh : u.count x ≤ 1 := hhi x hx
      rw [count_eq_zero.mpr h]
      omega
  · change (u-p+q).count a < u.count a
    have z := count_eq_zero.mpr (show a ∉ q from fun h => dis a h ap)
    rw [count_add,count_sub,z]
    have pp := count_pos.mpr ap
    have up := count_le_of_le a pu
    omega

end Erdos338.Trades
