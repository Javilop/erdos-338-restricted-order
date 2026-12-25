module

public import Petal

/-! Widely separated totals distinguish multisets of bounded equal cardinality. -/
@[expose] public section
set_option autoImplicit false
namespace Erdos338.Overlap
open Finset

variable {x : ℕ → ℕ} {u v : Multiset ℕ} {c n i j : ℕ}

theorem symbol_le_total (s : i ∈ u) : i ≤ u.sum := by
  calc
    i ≤ (i ::ₘ u.erase i).sum := by rw [Multiset.sum_cons]; exact Nat.le_add_right _ _
    _ = u.sum := by rw [Multiset.cons_erase s]

theorem total_le_size (x : ℕ → ℕ) (u : Multiset ℕ) (b : ℕ)
    (bound : ∀ i ∈ u, x i ≤ b) : (u.map x).sum ≤ u.card * b := by
  induction u using Multiset.induction_on with
  | empty => simp
  | cons i u ih =>
    have h := ih (fun a z => bound a (Multiset.mem_cons.mpr (.inr z)))
    have g := bound i (Multiset.mem_cons.mpr (.inl rfl))
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.succ_mul]
    omega

theorem has_largest (p : 0 < u.card) : ∃ i ∈ u, ∀ j ∈ u, j ≤ i := by
  have ne := Multiset.toFinset_nonempty.mpr (Multiset.card_pos.mp p)
  exact ⟨_, Multiset.mem_toFinset.mp (u.toFinset.max'_mem ne),
    fun j z => le_max' _ _ (Multiset.mem_toFinset.mpr z)⟩

theorem gap_compare (gap : ∀ i j, i < j → c * x i < x j)
    (step : StrictMono x) (cu : u.card ≤ c)
    (top : ∀ a ∈ u, a ≤ i) (s : j ∈ v) (ij : i < j) : (u.map x).sum < (v.map x).sum := by
  calc
    (u.map x).sum ≤ u.card * x i :=
      total_le_size x u _ fun a h => step.monotone (top a h)
    _ ≤ c * x i := Nat.mul_le_mul_right _ cu
    _ < x j := gap i j ij
    _ ≤ (v.map x).sum := symbol_le_total (Multiset.mem_map.mpr ⟨j,s,rfl⟩)

/-- Compare the two largest indices, then cancel one copy of their common label. -/
theorem equal_indices (pos : 0 < c) (gap : ∀ i j, i < j → c * x i < x j)
    (hn : n ≤ c) (cu : u.card = n) (cv : v.card = n)
    (eq : (u.map x).sum = (v.map x).sum) : u = v := by
  have step : StrictMono x := fun i j h =>
    (Nat.le_mul_of_pos_left _ pos).trans_lt (gap i j h)
  induction n generalizing u v with
  | zero => rw [Multiset.card_eq_zero.mp cu, Multiset.card_eq_zero.mp cv]
  | succ n ih =>
    obtain ⟨i,p,b⟩ := has_largest (show 0 < u.card by omega)
    obtain ⟨j,r,d⟩ := has_largest (show 0 < v.card by omega)
    have ij : i = j := by
      rcases lt_trichotomy i j with l|l|l
      · exact (eq.not_lt (gap_compare gap step (cu.le.trans hn) b r l)).elim
      · exact l
      exact (eq.symm.not_lt (gap_compare gap step (cv.le.trans hn) d p l)).elim
    subst j
    have reduce (w : Multiset ℕ) (h : i ∈ w) :
        x i + ((w.erase i).map x).sum = (w.map x).sum := by
      rw [← Multiset.sum_cons, ← Multiset.map_cons, Multiset.cons_erase h]
    have same := Nat.add_left_cancel ((reduce u p).trans (eq.trans (reduce v r).symm))
    have rem := ih (by omega)
      (by rw [Multiset.card_erase_of_mem p,cu]; rfl)
      (by rw [Multiset.card_erase_of_mem r,cv]; rfl) same
    exact (Multiset.cons_erase p).symm.trans
      ((congrArg (fun w : Multiset ℕ => i ::ₘ w) rem).trans (Multiset.cons_erase r))

theorem strong_of_gap {k : ℕ} (p : 0 < k)
    (gap : ∀ i j, i < j → 2*k * x i < x j) : Strong x k := by
  intro a b c d ha hb hc hd eq
  refine equal_indices (n:=2*k) (by omega) gap le_rfl ?_ ?_ ?_
  · rw [Multiset.card_add,card_val,card_val,ha,hb]
    omega
  · rw [Multiset.card_add,card_val,card_val,hc,hd]
    omega
  simpa only [Multiset.map_add, Multiset.sum_add, sum_eq_multiset_sum] using eq

end Erdos338.Overlap
