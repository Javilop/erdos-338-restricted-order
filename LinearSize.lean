import LinearRule
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A bound on the number of incidences passed to the last degree.
This is a bound on inputs, independent of how the primitive identities were computed. -/
namespace Erdos338.Trades
open Multiset

theorem ceiling {u : Multiset ℕ} {N : ℕ} (hm : ∀ x ∈ u, x ≤ N) :
    u.sum ≤ u.card * N := by
  induction u using Multiset.induction_on with
  | empty => simp
  | @cons x u ih =>
    have hy := hm x (mem_cons_self _ _)
    have hu := ih (fun y h => hm y (mem_cons_of_mem h))
    rw [sum_cons,card_cons,Nat.succ_mul]
    omega

theorem retained_bound {A : Set ℕ} {r N : ℕ} {S : Finset (Multiset ℕ)}
    (hw : ∀ u ∈ S, Word A r u ∧ Retain A r u ∧ ∀ x ∈ u, x ≤ N) :
    S.card ≤ r*N+1 := by
  rw [← Finset.card_range (r*N+1)]
  apply Finset.card_le_card_of_injOn Multiset.sum
  · intro u hu
    obtain ⟨wu,_,bound⟩ := hw _ hu
    have := ceiling bound
    rw [wu.2] at this
    exact Finset.mem_range.mpr (by omega)
  · intro u hu v hv e
    obtain ⟨wu,ru,_⟩ := hw _ hu
    obtain ⟨wv,rv,_⟩ := hw _ hv
    exact best_unique wu wv ((retain_best wu).mp ru) ((retain_best wv).mp rv) e

/-- Set r = h-1. Even if every possible pivot is tested, at most
    r(rN+1) inputs in the prefix reach a degree-h exchange. -/
theorem linear_size {A : Set ℕ} {r N : ℕ} (I : Finset (Multiset ℕ × ℕ))
    (hI : ∀ e ∈ I, Word A r e.1 ∧ Retain A r e.1 ∧ (∀ x ∈ e.1, x ≤ N) ∧ e.2 ∈ e.1) :
    I.card ≤ r*(r*N+1) := by
  have hw : ∀ u ∈ I.image Prod.fst, Word A r u ∧ Retain A r u ∧ ∀ x ∈ u, x ≤ N := by
    intro u hu
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨w,ret,h,_⟩ := hI _ he
    exact ⟨w,ret,h⟩
  apply le_trans _ (Nat.mul_le_mul_left r (retained_bound hw))
  apply Finset.card_le_mul_card_image
  intro u hu
  have hc := (hw u hu).1.2
  apply le_trans _ (u.toFinset_card_le.trans hc.le)
  apply Finset.card_le_card_of_injOn Prod.snd
  · intro e he
    obtain ⟨mem,eq⟩ := Finset.mem_filter.mp he
    exact Multiset.mem_toFinset.mpr (eq ▸ (hI _ mem).2.2.2)
  · intro e he f hf eq
    exact Prod.ext ((Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hf).2.symm) eq

end Erdos338.Trades
