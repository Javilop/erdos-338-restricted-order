import PairBasis

/-!
A missing primary pair can be repaired only by two distinct extra tags.
A separate residue obstruction gives the lower bound on ordinary order
without any sparsity or positivity assumption on the four predicates.
-/

set_option autoImplicit false
namespace Erdos338.Four.Pair
open Finset

variable {P Q E W : ℕ → Prop}

def Fail (P Q E W : ℕ → Prop) (n : ℕ) : Prop :=
  P n ∧ Q n ∧ ¬ ∃ t, Word E W n t

private def tag (E : ℕ → Prop) (x : ℕ) : Prop :=
  x = 1 ∨ x = 4 ∨ x = 10 ∨ ∃ t, E t ∧ x = 120*t + 31

private theorem splitBasis {x : ℕ} (hx : x ∈ basis P Q E W) :
    tag E x ∨ ∃ k, column P Q W k ∧ x = 3*k := by
  rcases hx with h | h | h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr (Or.inl h))
  · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
  · exact Or.inr h

private theorem tagMod {x : ℕ} (hx : tag E x) : x % 3 = 1 := by
  rcases hx with rfl | rfl | rfl | ⟨t, _, rfl⟩ <;> omega

/-- Two ordered tags, with a possible multiple of three as a third term.
The value k = 0 accounts for the case of just two summands. -/
private theorem impossiblePair {i x y k : ℕ} (hi : 0 < i)
    (bad : Fail P Q E W i) (hx : tag E x) (hy : tag E y) (lt : x < y)
    (hk : k = 0 ∨ column P Q W k) (total : x + y + 3*k = line i) : False := by
  unfold line at total
  rcases hk with rfl | hk
  · rcases hx with rfl | rfl | rfl | ⟨t, _, rfl⟩ <;>
      rcases hy with rfl | rfl | rfl | ⟨u, _, rfl⟩ <;> omega
  obtain ⟨_, h31, h33, h34, h0, h1, h3, h24⟩ := hk
  obtain ⟨hp, hq, noWord⟩ := bad
  rcases hx with rfl | rfl | rfl | ⟨t, ht, rfl⟩
  · rcases hy with rfl | rfl | rfl | ⟨u, _, rfl⟩
    · omega
    · have small := h3 (by omega)
      omega
    · exact h1 (by omega) (by omega) ((show i = k/40 by omega) ▸ hq)
    · exact h34 (by omega)
  · rcases hy with rfl | rfl | rfl | ⟨u, _, rfl⟩
    · omega
    · omega
    · exact h0 (by omega) ((show i = k/40 by omega) ▸ hp)
    · exact h33 (by omega)
  · rcases hy with rfl | rfl | rfl | ⟨u, _, rfl⟩
    · omega
    · omega
    · omega
    · exact h31 (by omega)
  · rcases hy with rfl | rfl | rfl | ⟨u, hu, rfl⟩
    · omega
    · omega
    · omega
    · exact noWord ⟨t, u, k/40, ht, hu, by omega, h24 (by omega), by omega⟩

/-- A positive failed index produces a genuinely missing restricted total. -/
theorem obstruction {i : ℕ} (hi : 0 < i) (bad : Fail P Q E W i) :
    line i ∉ resSumset (basis P Q E W) 3 := by
  rintro ⟨S, sub, sz, total⟩
  let T := S.filter (fun x => x % 3 = 1)
  let R := S \ T
  have tin : T ⊆ S := filter_subset _ _
  have tagged : ∀ x ∈ T, tag E x := by
    intro x h
    obtain ⟨hs, mod⟩ := mem_filter.mp h
    rcases splitBasis (sub x hs) with ht | ⟨k, _, eq⟩
    · exact ht
    · omega
  have rest : ∀ x ∈ R, ∃ k, column P Q W k ∧ x = 3*k := by
    intro x h
    obtain ⟨hs, ht⟩ := mem_sdiff.mp h
    rcases splitBasis (sub x hs) with hx | hx
    · exact (ht (mem_filter.mpr ⟨hs, tagMod hx⟩)).elim
    · exact hx
  have modT : (∑ x ∈ T, x) % 3 = T.card % 3 := by
    have ones : (∑ x ∈ T, x % 3) = ∑ _x ∈ T, (1 : ℕ) :=
      sum_congr rfl (fun x h => tagMod (tagged x h))
    rw [sum_nat_mod, ones]
    simp
  have modR : (∑ x ∈ R, x) % 3 = 0 := by
    have zeros : ∀ x ∈ R, x % 3 = 0 := by
      intro x hx
      obtain ⟨k, _, eq⟩ := rest x hx
      omega
    rw [sum_nat_mod, sum_eq_zero zeros, Nat.zero_mod]
  have sums : (∑ x ∈ R, x) + (∑ x ∈ T, x) = line i :=
    (sum_sdiff (f := fun x => x) tin).trans total
  have cards : R.card + T.card = S.card := card_sdiff_add_card_eq_card tin
  have two : T.card = 2 := by unfold line at sums; omega
  have rem : ∃ k, (k = 0 ∨ column P Q W k) ∧ (∑ x ∈ R, x) = 3*k := by
    by_cases empty : R.card = 0
    · exact ⟨0, Or.inl rfl, by rw [card_eq_zero.mp empty, sum_empty, Nat.mul_zero]⟩
    obtain ⟨x, ex⟩ := card_eq_one.mp (show R.card = 1 by omega)
    obtain ⟨k, hk, eq⟩ := rest x (by rw [ex]; simp)
    exact ⟨k, Or.inr hk, by rw [ex, sum_singleton, eq]⟩
  obtain ⟨k, hk, rk⟩ := rem
  obtain ⟨x, y, ne, te⟩ := card_eq_two.mp two
  have hx := tagged x (by rw [te]; simp)
  have hy := tagged y (by rw [te]; simp)
  rw [rk, te, sum_pair ne] at sums
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact impossiblePair hi bad hx hy lt hk (by omega)
  · exact impossiblePair hi bad hy hx gt hk (by omega)

/-- The progression 120*n+23 is missed at budget two, even with repetitions. -/
theorem leastThree (P Q E W : ℕ → Prop) (t : ℕ)
    (ho : HasOrder (basis P Q E W) t) : 3 ≤ t := by
  obtain ⟨N, all⟩ := Filter.eventually_atTop.mp ho
  obtain ⟨S, sub, sz, total⟩ := all (3*(40*N+7)+2) (by omega)
  by_contra small
  have sizes : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  rcases sizes with h0 | h1 | h2
  · rw [Multiset.card_eq_zero.mp h0, Multiset.sum_zero] at total
    omega
  · obtain ⟨x, rfl⟩ := Multiset.card_eq_one.mp h1
    rw [Multiset.sum_singleton] at total
    rcases sub x (by simp) with eq | eq | eq | ⟨u, _, eq⟩ | ⟨u, _, eq⟩ <;> omega
  · obtain ⟨x, y, rfl⟩ := Multiset.card_eq_two.mp h2
    have hx := sub x (by simp)
    have hy := sub y (by simp)
    simp at total
    rcases hx with ex | ex | ex | ⟨u, _, ex⟩ | ⟨u, _, ex⟩ <;>
      rcases hy with ey | ey | ey | ⟨v, _, ey⟩ | ⟨v, _, ey⟩ <;> omega

end Erdos338.Four.Pair
