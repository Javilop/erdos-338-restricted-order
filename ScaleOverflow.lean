import ScaleBlock
import ScaleFloor
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! An overload forced by group comparisons, with no arity-dependent precision. -/
set_option autoImplicit false
namespace Erdos338.Overlap.Scales
open Finset

variable {E : Finset ℕ} {m r : ℕ} {A : Set ℕ} {t x d : ℕ → ℕ} {u v : ℕ}

/-- An equal total on a small group forces the common displacement of
its neighboring group comparisons to vanish modulo the same number. -/
theorem zero_shift (ne : E.Nonempty) (sm : 4*(∑ i ∈ E, x i) < m)
    (eq : (∑ i ∈ E, t i) = ∑ i ∈ E, x i)
    (step : ∀ i ∈ E, t i + u ≡ x i + v [MOD m]) : u ≡ v [MOD m] := by
  obtain ⟨i,p,h⟩ : ∃ i ∈ E, x i ≤ t i := by
    by_contra! less
    exact eq.not_lt (sum_lt_sum_of_nonempty ne less)
  obtain ⟨j,q,g⟩ : ∃ j ∈ E, t j ≤ x j := by
    by_contra! less
    exact eq.symm.not_lt (sum_lt_sum_of_nonempty ne less)
  have both := (step i p).add (step j q).symm
  rw [Nat.add_add_add_comm, Nat.add_add_add_comm (x i), Nat.add_comm v u] at both
  have cmp := Nat.ModEq.add_right_cancel' _ both
  have bounded (f : ℕ → ℕ) (j : ℕ) (r : j ∈ E) : f j ≤ ∑ a ∈ E, f a :=
    single_le_sum (fun _ _ => Nat.zero_le _) r
  have := bounded t i p
  have := bounded t j q
  have := bounded x i p
  have := bounded x j q
  have zero := cmp.eq_of_lt_of_lt (by omega) (by omega)
  have same : t i ≡ x i [MOD m] := by rw [show t i = x i by omega]
  exact same.add_left_cancel (step i p)

theorem displacement
    (base : (∑ i ∈ E, t i) ≡ (∑ i ∈ E, x i) [MOD m])
    (moves : ∀ j ∈ E, (∑ i ∈ E.erase j, t i) + v ≡ (∑ i ∈ E.erase j, x i) + u [MOD m]) :
    ∀ j ∈ E, t j + u ≡ x j + v [MOD m] := by
  intro j p
  have left := sum_erase_add E t p
  have right := sum_erase_add E x p
  let d := (∑ i ∈ E.erase j, t i) + (∑ i ∈ E.erase j, x i)
  have l : d + (t j + u) = (∑ i ∈ E, t i) + ((∑ i ∈ E.erase j, x i) + u) := by
    unfold d
    omega
  have r : d + (x j + v) = (∑ i ∈ E, x i) + ((∑ i ∈ E.erase j, t i) + v) := by
    unfold d
    omega
  apply Nat.ModEq.add_left_cancel' d
  rw [l,r]
  exact base.add (moves j p).symm

/-- Only residues of k+1 groups of k rows enter. The original clean group
must overshoot its prescribed weight by at least the full modulus. -/
theorem group_overload (ok : Aligned A) (Y : ℕ → Multiset ℕ)
    (ne : E.Nonempty) (low : ∀ i ∈ E, d i ≤ r)
    (small : 4 * (∑ i ∈ E, weight d i) < 4*4^r)
    (power : ∀ i ∈ E, 4^(d i) ∈ A)
    (clean : ∀ i ∈ E, (∀ a ∈ Y i, a ∈ A) ∧ (Y i).Nodup ∧ (Y i).card ≤ 4)
    (base : (∑ i ∈ E, (Y i).sum) ≡ (∑ i ∈ E, weight d i) [MOD 4*4^r])
    (moves : ∀ j ∈ E, (∑ i ∈ E.erase j, (Y i).sum) + v ≡
      (∑ i ∈ E.erase j, weight d i) + u [MOD 4*4^r]) :
    (∑ i ∈ E, weight d i) + 4*4^r ≤ ∑ i ∈ E, (Y i).sum := by
  by_contra! lt
  have z₁ := Nat.eq_zero_of_dvd_of_lt base.dvd' (by omega)
  have z₂ := Nat.eq_zero_of_dvd_of_lt base.symm.dvd' (by omega)
  have e : (∑ i ∈ E, (Y i).sum) = ∑ i ∈ E, weight d i := by omega
  have step := displacement base moves
  have shift := zero_shift ne small e step
  have overload (i : ℕ) (h : i ∈ E) : weight d i < (Y i).sum := by
    have div : 4*4^(d i) ∣ 4*4^r := Nat.mul_dvd_mul_left _ (pow_dvd_pow _ (low i h))
    have res := (shift.add_right_cancel (step i h)).of_dvd div
    obtain ⟨a,nd,sz⟩ := clean i h
    have := residue_floor ok (power i h) a nd sz res
    have pos : 0 < (4:ℕ)^(d i) := Nat.pow_pos (by decide)
    unfold weight
    omega
  exact e.symm.not_lt (sum_lt_sum_of_nonempty ne overload)

end Erdos338.Overlap.Scales
