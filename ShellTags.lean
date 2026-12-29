import ShellSeeds

/-!
The three tags have residue one. Two ordinary summands cannot cover large
targets of residue two. For a distinct triple of that residue, two different
tags leave a uniquely determined multiple of three.
-/
set_option autoImplicit false
namespace Erdos338.Four.Shell
open Finset

variable {A : Set ℕ}

/-- A full tail of multiples of three and the tag one give exact order three. -/
theorem orderThree (tags : ∀ a ∈ A, a = 1 ∨ a = 4 ∨ a = 10 ∨ a % 3 = 0)
    (one : 1 ∈ A) (tail : ∃ D : ℕ, ∀ n : ℕ, D ≤ n → n % 3 = 0 → n ∈ A) :
    HasOrder A 3 ∧ ∀ t, HasOrder A t → 3 ≤ t := by
  constructor
  · obtain ⟨D, large⟩ := tail
    apply Filter.eventually_atTop.mpr
    refine ⟨D + 2, ?_⟩
    intro n hn
    have hr := Nat.mod_lt n (by decide : 0 < 3)
    have mem := large (n - n%3) (by omega) (by omega)
    refine ⟨(n - n%3) ::ₘ Multiset.replicate (n%3) 1, ?_, ?_, ?_⟩
    · intro a ha
      rcases Multiset.mem_cons.mp ha with rfl | ha
      · exact mem
      · exact (Multiset.mem_replicate.mp ha).2.symm ▸ one
    · rw [Multiset.card_cons, Multiset.card_replicate]
      omega
    · rw [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one]
      omega
  · intro t h
    obtain ⟨N, all⟩ := Filter.eventually_atTop.mp h
    obtain ⟨S, sub, sz, total⟩ := all (3*N+23) (by omega)
    by_contra small
    have cases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
    rcases cases with h0 | h1 | h2
    · rw [Multiset.card_eq_zero.mp h0, Multiset.sum_zero] at total
      omega
    · obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp h1
      rw [Multiset.sum_singleton] at total
      have := tags a (sub a (by simp))
      omega
    · obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.mp h2
      have ha := tags a (sub a (by simp))
      have hb := tags b (sub b (by simp))
      simp at total
      omega

private theorem tagPairs :
    ∀ T ∈ ({1,4,10} : Finset ℕ).powerset, (∑ a ∈ T, a) % 3 = 2 →
    T.card = 2 ∧ ((∑ a ∈ T, a) = 5 ∨ (∑ a ∈ T, a) = 11 ∨ (∑ a ∈ T, a) = 14) := by
  decide

/-- Three omissions block the three possible distinct tag pairs. -/
theorem gapThree (tags : ∀ a ∈ A, a = 1 ∨ a = 4 ∨ a = 10 ∨ a % 3 = 0)
    (one : 1 ∈ A) {b : ℕ} (hb : b+15 ∈ A) (pos : 0 < b) (hb3 : b%3 = 0)
    (h3 : b+3 ∉ A) (h6 : b+6 ∉ A) (h12 : b+12 ∉ A) :
    collision A 3 (b+17) ∧ b+17 ∉ resSumset A 3 := by
  constructor
  · have hp : 0 < b+15 := Nat.add_pos_left pos _
    exact ⟨{1,1,b+15}, by simp [hb, hp, one], by simp, by simp, by simp; omega⟩
  rintro ⟨S, sub, sz, total⟩
  let T := S ∩ {1,4,10}
  let R := S \ T
  have tin : T ⊆ S := inter_subset_left
  have rest : ∀ a ∈ R, a % 3 = 0 := by
    intro a ha
    obtain ⟨hs, ht⟩ := mem_sdiff.mp ha
    have ne : a ∉ ({1,4,10} : Finset ℕ) := fun h => ht (mem_inter.mpr ⟨hs,h⟩)
    simp at ne
    have := tags a (sub a hs)
    omega
  have modR : (∑ a ∈ R, a) % 3 = 0 := by
    rw [sum_nat_mod, sum_eq_zero rest, Nat.zero_mod]
  have sums : (∑ a ∈ R, a) + (∑ a ∈ T, a) = b+17 :=
    (sum_sdiff (f := fun a => a) tin).trans total
  have cards : R.card + T.card = S.card := card_sdiff_add_card_eq_card tin
  obtain ⟨two, pairs⟩ := tagPairs T (mem_powerset.mpr inter_subset_right) (by omega)
  have size : R.card = 1 := by
    by_cases empty : R.card = 0
    · rw [card_eq_zero.mp empty, sum_empty] at sums
      omega
    omega
  obtain ⟨a, eq⟩ := card_eq_one.mp size
  have ha := sub a (mem_sdiff.mp (show a ∈ R by rw [eq]; simp)).1
  rw [eq, sum_singleton] at sums
  have av : a = b+3 ∨ a = b+6 ∨ a = b+12 := by omega
  rcases av with rfl | rfl | rfl
  · exact h3 ha
  · exact h6 ha
  · exact h12 ha

end Erdos338.Four.Shell
