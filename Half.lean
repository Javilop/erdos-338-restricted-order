import Even
import Mathlib.Algebra.BigOperators.Intervals

namespace Erdos338
open Filter
open scoped Classical

/-- At least (j − i − C)/2 members of A in every interval [i,j). -/
def HalfIntervals (A : Set ℕ) :=
  ∃ C : ℤ, ∀ i j : ℕ, i ≤ j →
    (j : ℤ) - i ≤ 2 * (((Finset.Ico i j).filter (· ∈ A)).card : ℤ) + C

theorem lower_of_count {A : Set ℕ} (h : HalfIntervals A) : LowerHalf A := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, ?_⟩
  intro i j hij
  have he : walk A j - walk A i =
      2 * (((Finset.Ico i j).filter (· ∈ A)).card : ℤ) - ((j : ℤ) - i) := by
    unfold walk
    rw [← Finset.sum_Ico_eq_sub _ hij]
    have unit : ∀ a, tick A a = (if a ∈ A then (2 : ℤ) else 0) - 1 :=
      fun a => by unfold tick; split <;> rfl
    simp_rw [unit]
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const,
      Finset.sum_const, Nat.card_Ico]
    simp [Nat.cast_sub hij, mul_comm]
  have := hC i j hij
  omega

theorem even_off_diagonal {A : Set ℕ} (h : HalfIntervals A) :
    ∀ᶠ c : ℕ in atTop, ∃ x ∈ A, ∃ y ∈ A, x < y ∧ x + y = 2*c :=
  even_pairs (lower_of_count h)

theorem ordinary_two {A : Set ℕ} {n : ℕ} {s : Multiset ℕ}
    (hs : ∀ x ∈ s, x ∈ A) (hc : s.card ≤ 2) (he : s.sum = n) :
    Hits A 2 n ∨ ∃ c : ℕ, n = 2*c := by
  by_cases hn : s.Nodup
  · exact .inl ⟨⟨s, hn⟩, hs, hc, by
      change ((s.map id).sum) = n
      rwa [Multiset.map_id]⟩
  have hd : s.card = 2 := by
    by_contra hbad
    apply hn
    rw [Multiset.nodup_iff_count_le_one]
    intro a
    have := Multiset.count_le_card a s
    omega
  obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.mp hd
  have same : a = b := by
    by_contra h
    exact hn (by simp [h])
  subst b
  simp at he
  exact .inr ⟨a, by omega⟩

theorem two_restricted {A : Set ℕ} (h : HalfIntervals A) (ho : HasOrder A 2) :
    HasRestrictedOrder A 2 := by
  obtain ⟨C, hC⟩ := eventually_atTop.mp (even_off_diagonal h)
  unfold HasRestrictedOrder
  filter_upwards [ho, eventually_ge_atTop (2*C)] with n hn hlarge
  obtain ⟨s, hs, hc, he⟩ := hn
  rcases ordinary_two hs hc he with ht | ⟨c, rfl⟩
  · exact ht
  obtain ⟨x, hx, y, hy, hlt, hxy⟩ := hC c (by omega)
  refine ⟨{x,y}, ?_, by simp [hlt.ne], by simpa [hlt.ne] using hxy⟩
  intro a ha
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl
  · exact hx
  · exact hy

theorem two_equality {A : Set ℕ} (h : HalfIntervals A) (ho : HasOrder A 2)
    (hmin : ∀ t, HasOrder A t → 2 ≤ t) :
    restrictedOrder A = basisOrder A := by
  refine le_antisymm ((restrictedOrder_le (two_restricted h ho)).trans ?_)
    (ordinary_le_restricted A)
  exact le_iInf fun t => le_iInf fun ht => ENat.natCast_le_natCast.mpr (hmin t ht)

end Erdos338
