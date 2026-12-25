import Half

namespace Erdos338
open Filter
open scoped Classical

/-- At fixed radius c the reflected walk difference is always odd. -/
theorem walk_parity (A : Set ℕ) (n : ℕ) :
    ∃ k : ℤ, walk A n = n + 2*k := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    rw [walk_succ, hk]
    unfold tick
    split
    · exact ⟨k, by omega⟩
    · exact ⟨k-1, by omega⟩

theorem gap_odd (A : Set ℕ) {c i : ℕ} (hi : i ≤ c) :
    gap A c i ≠ 0 := by
  obtain ⟨a, ha⟩ := walk_parity A i
  obtain ⟨b, hb⟩ := walk_parity A (2*c+1-i)
  unfold gap
  omega

/-- A drop locates a representation with the first summand in a prescribed interval. -/
theorem drop_pair (A : Set ℕ) {c i j : ℕ} (hij : i ≤ j) (hj : j ≤ c)
    (hdrop : gap A c j < gap A c i) :
    ∃ x, i ≤ x ∧ x < j ∧ x ∈ A ∧ (2*c-x) ∈ A := by
  induction j, hij using Nat.le_induction with
  | base => exact (lt_irrefl _ hdrop).elim
  | succ j hij ih =>
    by_cases h : gap A c j < gap A c i
    · obtain ⟨x, hl, hu, hx, hy⟩ := ih (by omega) h
      exact ⟨x, hl, by omega, hx, hy⟩
    have d : gap A c (j+1) < gap A c j := lt_of_lt_of_le hdrop (le_of_not_gt h)
    unfold gap at d
    rw [show 2*c+1-j = (2*c-j)+1 by omega, show 2*c+1-(j+1) = 2*c-j by omega,
      walk_succ A (2*c-j), walk_succ A j] at d
    refine ⟨j, hij, by omega, ?_⟩
    unfold tick at d
    split_ifs at d <;> first | exact ⟨by assumption, by assumption⟩ | omega

/-- Arbitrarily late, fixed finite intervals each reach *every* sufficiently
large even target via one small summand and one unrestricted summand. -/
theorem late_window {A : Set ℕ} (hA : LowerHalf A) (L : ℕ) :
    ∃ j > L, ∀ c ≥ j, ∃ x, L ≤ x ∧ x < j ∧ x ∈ A ∧ (2*c-x) ∈ A := by
  obtain ⟨C, hC⟩ := hA
  by_cases upper : ∃ b, ∀ i, walk A i ≤ b
  · obtain ⟨b, hb⟩ := upper
    obtain ⟨m, ⟨i, hLi, rfl⟩, hmin⟩ := Int.exists_least_of_bdd
      (P := fun z => ∃ i, L ≤ i ∧ walk A i = z)
      ⟨walk A L - C, by rintro _ ⟨i, hl, rfl⟩; exact hC L i hl⟩
      ⟨_, L, le_rfl, rfl⟩
    obtain ⟨M, ⟨j, hij, rfl⟩, hmax⟩ := Int.exists_greatest_of_bdd
      (P := fun z => ∃ j, i ≤ j ∧ walk A j = z)
      ⟨b, by rintro _ ⟨j, _, rfl⟩; exact hb j⟩ ⟨_, i, le_rfl, rfl⟩
    have step : ∀ c ≥ j, ∃ x, L ≤ x ∧ x < j ∧ x ∈ A ∧ (2*c-x) ∈ A := by
      intro c hc
      have hpos : 0 ≤ gap A c i :=
        sub_nonneg.mpr (hmin _ ⟨2*c+1-i, by omega, rfl⟩)
      have hneg : gap A c j ≤ 0 :=
        sub_nonpos.mpr (hmax _ ⟨2*c+1-j, by omega, rfl⟩)
      have := gap_odd A (show i ≤ c by omega)
      obtain ⟨x, hl, hu, hx, hy⟩ := drop_pair A hij hc (by omega)
      exact ⟨x, by omega, hu, hx, hy⟩
    obtain ⟨x, hl, hu, _⟩ := step j le_rfl
    exact ⟨j, by omega, step⟩
  · push Not at upper
    obtain ⟨j, h⟩ := upper (walk A L + C)
    have hLj : L < j := lt_of_not_ge (fun hle => by have := hC j L hle; omega)
    refine ⟨j, hLj, ?_⟩
    intro c hc
    apply drop_pair A hLj.le hc
    have := hC (2*c+1-j) (2*c+1-L) (by omega)
    unfold gap
    omega

/-- For any desired multiplicity, the smaller summands may all be
selected from one fixed finite window beyond an arbitrary cutoff. -/
theorem many_even_pairs {A : Set ℕ} (hA : HalfIntervals A) (L k : ℕ) :
    ∃ J ≥ L, ∀ c ≥ J, ∃ X : Finset ℕ, X.card = k ∧
      ∀ x ∈ X, L ≤ x ∧ x < J ∧ x ∈ A ∧ (2*c-x) ∈ A ∧ x < 2*c-x := by
  induction k with
  | zero => exact ⟨L, le_rfl, fun c _ => ⟨∅, rfl, by simp⟩⟩
  | succ k ih =>
    obtain ⟨j, hLj, hb⟩ := ih
    obtain ⟨J, hjJ, next⟩ := late_window (lower_of_count hA) j
    refine ⟨J, by omega, ?_⟩
    intro c hc
    obtain ⟨X, hX, hgood⟩ := hb c (by omega)
    obtain ⟨x, hl, hu, hx, hy⟩ := next c hc
    have hnew : x ∉ X := fun hin => (not_lt.mpr hl) (hgood _ hin).2.1
    refine ⟨insert x X, by rw [Finset.card_insert_of_notMem hnew, hX], ?_⟩
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | hin
    · exact ⟨by omega, hu, hx, hy, by omega⟩
    · obtain ⟨h1, h2, more⟩ := hgood a hin
      exact ⟨h1, by omega, more⟩

end Erdos338
