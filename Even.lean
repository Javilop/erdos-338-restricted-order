import Rows
import Mathlib.Order.Int.LeastGreatest

/-!
One-sided interval discrepancy at order two.
No basis assumption is needed to represent all large even integers.
-/

namespace Erdos338
open Filter
open scoped Classical

def OffPair (A : Set ℕ) (n : ℕ) := ∃ x ∈ A, ∃ y ∈ A, x < y ∧ x + y = n

noncomputable def tick (A : Set ℕ) (n : ℕ) : ℤ := if n ∈ A then 1 else -1

noncomputable def walk (A : Set ℕ) (n : ℕ) : ℤ := ∑ x ∈ Finset.range n, tick A x

@[simp] theorem walk_zero (A : Set ℕ) : walk A 0 = 0 := by simp [walk]

theorem walk_succ (A : Set ℕ) (n : ℕ) : walk A (n+1) = walk A n + tick A n :=
  Finset.sum_range_succ _ _

def LowerHalf (A : Set ℕ) :=
  ∃ C : ℤ, ∀ i j : ℕ, i ≤ j → walk A i - C ≤ walk A j

noncomputable def gap (A : Set ℕ) (c t : ℕ) : ℤ :=
  walk A (2*c+1-t) - walk A t

theorem gap_end (A : Set ℕ) (c : ℕ) : gap A c c = tick A c := by
  unfold gap
  rw [show 2*c+1-c = c+1 by omega, walk_succ]
  omega

theorem step_gap {A : Set ℕ} {c t : ℕ} (h : ¬ OffPair A (2*c)) (ht : t < c) :
    gap A c (t+1) = gap A c t ∨ gap A c (t+1) = gap A c t + 2 := by
  have bad : t ∈ A → 2*c-t ∉ A :=
    fun hh h' => h ⟨t, hh, _, h', by omega, by omega⟩
  unfold gap
  rw [show 2*c+1-t = (2*c-t)+1 by omega, show 2*c+1-(t+1) = 2*c-t by omega,
    walk_succ A (2*c-t), walk_succ A t]
  unfold tick
  split_ifs <;> first | omega | exact (bad (by assumption) (by assumption)).elim

theorem gap_order {A : Set ℕ} {c i j : ℕ} (h : ¬ OffPair A (2*c))
    (hij : i ≤ j) (hj : j ≤ c) :
    ∃ k : ℕ, gap A c j = gap A c i + 2*k := by
  induction j, hij using Nat.le_induction with
  | base => exact ⟨0, by simp⟩
  | succ j _ ih =>
    obtain ⟨k, hk⟩ := ih (by omega)
    rcases step_gap h (show j < c by omega) with he | he
    · exact ⟨k, by omega⟩
    · exact ⟨k+1, by omega⟩

theorem even_pairs {A : Set ℕ} (hA : LowerHalf A) :
    ∀ᶠ c : ℕ in atTop, OffPair A (2*c) := by
  obtain ⟨C, hC⟩ := hA
  by_contra hf
  have failures : ∀ N, ∃ c ≥ N, ¬ OffPair A (2*c) := by
    intro N
    by_contra! h
    exact hf (eventually_atTop.mpr ⟨N, h⟩)
  have bound : ∀ t, walk A t ≤ 1+C := by
    intro t
    obtain ⟨c, hc, h⟩ := failures t
    have low := hC t (2*c+1) (by omega)
    obtain ⟨k, hk⟩ := gap_order h (Nat.zero_le c) le_rfl
    rw [gap_end] at hk
    have hz : gap A c 0 = walk A (2*c+1) := by simp [gap]
    have hu : tick A c ≤ 1 := by unfold tick; split <;> omega
    omega
  obtain ⟨m, ⟨i, rfl⟩, hmin⟩ := Int.exists_least_of_bdd
    (P := fun z => ∃ i, walk A i = z)
    ⟨walk A 0 - C, by rintro _ ⟨i, rfl⟩; exact hC 0 i (Nat.zero_le _)⟩
    ⟨_, 0, rfl⟩
  obtain ⟨M, ⟨j, hij, rfl⟩, hmax⟩ := Int.exists_greatest_of_bdd
    (P := fun z => ∃ j, i ≤ j ∧ walk A j = z)
    ⟨1+C, by rintro _ ⟨j, _, rfl⟩; exact bound j⟩ ⟨_, i, le_rfl, rfl⟩
  obtain ⟨c, hc, h⟩ := failures j
  have hpos : 0 ≤ gap A c i :=
    sub_nonneg.mpr (hmin _ ⟨_, rfl⟩)
  have hneg : gap A c j ≤ 0 :=
    sub_nonpos.mpr (hmax _ ⟨2*c+1-j, by omega, rfl⟩)
  obtain ⟨a, ha⟩ := gap_order h hij hc
  obtain ⟨b, hb⟩ := gap_order h hc le_rfl
  rw [gap_end] at hb
  unfold tick at hb
  split at hb <;> omega

end Erdos338
