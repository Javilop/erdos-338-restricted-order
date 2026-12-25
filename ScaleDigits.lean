import Petal
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! One fixed sequence of pure scales is sufficient at all arities. -/
set_option autoImplicit false
namespace Erdos338.Overlap.Scales
open Finset

variable {V a b : Finset ℕ} {u v d : ℕ → ℕ}

/-- The proof compares one base-four place at a time. Smaller places
have already agreed, and larger places vanish modulo the next power. -/
theorem equal_digits (inc : StrictMono d) (small : ∀ i, u i < 4) (less : ∀ i, v i < 4)
    (eq : (∑ i ∈ V, 4^(d i)*u i) ≡ (∑ i ∈ V, 4^(d i)*v i) [MOD 4*4^(V.sup d)]) :
    ∀ i ∈ V, u i = v i := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro h
    let m := 4^(d i) * 4
    have away (j : ℕ) (p : j ∈ V.erase i) :
        4^(d j)*u j ≡ 4^(d j)*v j [MOD m] := by
      obtain ⟨ne,s⟩ := mem_erase.mp p
      rcases lt_or_gt_of_ne ne with l|l
      · rw [ih j l s]
      have dvd : m ∣ 4^(d j) := by
        unfold m
        rw [← Nat.pow_succ]
        exact pow_dvd_pow _ (inc l)
      exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left dvd (u j))).trans
        (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left dvd (v j))).symm
    have div : m ∣ 4*4^(V.sup d) := by
      unfold m
      rw [Nat.mul_comm]
      exact Nat.mul_dvd_mul_left _ (pow_dvd_pow _ (le_sup h))
    have total := eq.of_dvd div
    rw [← sum_erase_add _ _ h, ← sum_erase_add V (fun j => 4^(d j)*v j) h] at total
    have digit := Nat.ModEq.mul_left_cancel' (Nat.pow_pos (by decide : 0 < 4)).ne'
      ((Nat.ModEq.sum away).add_left_cancel total)
    exact digit.eq_of_lt_of_lt (small i) (less i)

theorem weight_by_count (inc : a ⊆ V) (w : ℕ → ℕ) :
    (∑ i ∈ V, w i * a.val.count i) = ∑ i ∈ a, w i := by
  rw [← sum_subset inc (fun i _ h => by rw [Multiset.count_eq_zero.mpr h, Nat.mul_zero])]
  refine sum_congr rfl ?_
  intro i h
  have pos := Multiset.count_pos.mpr (show i ∈ a.val from h)
  have bound := Multiset.nodup_iff_count_le_one.mp a.nodup i
  rw [show a.val.count i = 1 by omega, Nat.mul_one]

theorem pair_weight (sa : a ⊆ V) (sb : b ⊆ V) (w : ℕ → ℕ) :
    (∑ i ∈ V, w i * (a.val + b.val).count i) = (∑ i ∈ a, w i) + ∑ i ∈ b, w i := by
  simp only [Multiset.count_add, Nat.mul_add, sum_add_distrib, weight_by_count sa,
    weight_by_count sb]

/-- Two sets contribute at most two copies of each scale, independently
of their sizes. No arity-dependent spacing is required. -/
theorem digit_identity (inc : StrictMono d) {c e : Finset ℕ}
    (sa : a ⊆ V) (sb : b ⊆ V) (sc : c ⊆ V) (se : e ⊆ V)
    (eq : (∑ i ∈ a, 3*4^(d i)) + (∑ i ∈ b, 3*4^(d i)) ≡
      (∑ i ∈ c, 3*4^(d i)) + (∑ i ∈ e, 3*4^(d i)) [MOD 4*4^(V.sup d)]) :
    a.val + b.val = c.val + e.val := by
  have bound (s t : Finset ℕ) (i : ℕ) : (s.val + t.val).count i < 4 := by
    have := Multiset.nodup_iff_count_le_one.mp s.nodup i
    have := Multiset.nodup_iff_count_le_one.mp t.nodup i
    rw [Multiset.count_add]
    omega
  have w : (∑ i ∈ V, 4^(d i) * (a.val + b.val).count i) ≡
      (∑ i ∈ V, 4^(d i) * (c.val + e.val).count i) [MOD 4*4^(V.sup d)] := by
    rw [pair_weight sa sb,pair_weight sc se]
    simp only [← mul_sum, ← Nat.mul_add] at eq
    have h : Nat.Coprime 4 3 := by decide
    exact Nat.ModEq.cancel_left_of_coprime (h.mul_left (h.pow_left _)) eq
  apply Multiset.ext.mpr
  intro i
  by_cases h : i ∈ V
  · exact equal_digits inc (bound a b) (bound c e) w i h
  have no (s : Finset ℕ) (sub : s ⊆ V) : s.val.count i = 0 :=
    Multiset.count_eq_zero.mpr (fun p => h (sub p))
  rw [Multiset.count_add,Multiset.count_add,no _ sa,no _ sb,no _ sc,no _ se]

end Erdos338.Overlap.Scales
