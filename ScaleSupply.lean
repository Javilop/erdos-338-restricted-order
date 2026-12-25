import ScaleAlphabet

/-! Abundant pure scales from ordinary representations of powers of four. -/
set_option autoImplicit false
namespace Erdos338.Overlap.Scales
open Finset

variable {A : Set ℕ} {S : Multiset ℕ} {r n : ℕ}

/-- A representation of 4 at the current layer uses a 1 or a 4.
Without both, its only possible entries are 0 and 3. -/
theorem four_symbols (ok : Aligned A) (a : Layer A r S) (total : S.sum = 4) :
    4^r ∈ A ∨ 4^(r+1) ∈ A := by
  by_contra! h
  obtain ⟨c,p,level⟩ := ok r
  have div3 : ∀ i ∈ S, i%3 = 0 := by
    intro i mem
    have le : i ≤ 4 := by
      have t := congrArg Multiset.sum (Multiset.cons_erase mem)
      rw [Multiset.sum_cons] at t
      omega
    have s := a i mem
    have ne1 : i ≠ 1 := by rintro rfl; exact h.1 (by simpa using s)
    have ne4 : i ≠ 4 := by rintro rfl; exact h.2 (by rw [Nat.pow_succ]; exact s)
    have := level i s
    omega
  have m := uniform_sum div3
  simp [Nat.ModEq,total] at m

/-- The divisibility steps use only ordinary words of length at most four. -/
theorem adjacent_powers (ok : Aligned A) (a : Layer A r S) (sz : S.card ≤ 4)
    (total : S.sum = 4^(n+1)) : 4^(r+n) ∈ A ∨ 4^(r+n+1) ∈ A := by
  induction n generalizing r S with
  | zero => exact four_symbols ok a (by simpa using total)
  | succ n ih =>
    rw [Nat.pow_succ'] at total
    have div : S.sum%8 = 0 := by
      rw [Nat.pow_succ'] at total
      omega
    have d := (four_carry ok a sz (by omega)).resolve_right (fun h => by have := h.2.1; omega)
    obtain ⟨T,lay,num,sum,_⟩ := divide_layer a d
    rw [show r+n.succ = r+1+n by omega]
    exact ih lay (num.le.trans sz) (by omega)

/-- For an aligned basis of order four, every sufficiently late pair of
consecutive powers of four meets the alphabet. -/
theorem all_late_pairs (ok : Aligned A) (ho : HasOrder A 4) :
    ∃ b : ℕ, ∀ n : ℕ, b ≤ n → 4^n ∈ A ∨ 4^(n+1) ∈ A := by
  obtain ⟨b,good⟩ := Filter.eventually_atTop.mp ho
  refine ⟨b, fun n h => ?_⟩
  have s : n+1 < 4^(n+1) := Nat.lt_pow_self (by decide)
  obtain ⟨S,u,sz,e⟩ := good (4^(n+1)) (by omega)
  have a : Layer A 0 S := by simpa [Layer] using u
  simpa using adjacent_powers ok a sz e

/-- Each pair of adjacent scales supplies one step. The sequence is independent
of both the group size k and the length of the input. -/
theorem ladder (ok : Aligned A) (ho : HasOrder A 4) :
    ∃ (b : ℕ) (d : ℕ → ℕ), StrictMono d ∧ (∀ i, 4^(d i) ∈ A) ∧
      ∀ i, b + 2*i ≤ d i ∧ d i ≤ b + 2*i + 1 := by
  obtain ⟨b,late⟩ := all_late_pairs ok ho
  have pick (i : ℕ) : ∃ j : ℕ, 4^j ∈ A ∧ b+2*i ≤ j ∧ j ≤ b+2*i+1 := by
    rcases late (b+2*i) (by omega) with a|a
    · exact ⟨_,a,le_rfl,by omega⟩
    exact ⟨_,a,by omega,le_rfl⟩
  choose d mem lo hi using pick
  refine ⟨b,d,?_,mem,fun i => ⟨lo i,hi i⟩⟩
  intro i j h
  have := hi i
  have := lo j
  omega

end Erdos338.Overlap.Scales
