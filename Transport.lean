import Normalize
import SignCell

/-! A scalar binomial acts on the entire space precisely when its two degrees
    preserve the inclusions of coefficient spaces. -/
noncomputable section
namespace Erdos338.Dilations
open Finset Polynomial
variable {h n : ℕ} {A : Set ℕ}

def shift (A : Set ℕ) (h d : ℕ) : Prop :=
  ∀ n, fiber A h n ≤ fiber A h (d+n)

theorem shift_zero : shift A h 0 := by
  intro n
  simp

theorem shift_add {d e : ℕ} (hd : shift A h d) (he : shift A h e) :
    shift A h (d+e) := by
  intro n
  rw [Nat.add_assoc]
  exact (he n).trans (hd _)

theorem shift_mul {d : ℕ} (hd : shift A h d) (k : ℕ) : shift A h (k*d) := by
  induction k with
  | zero => rw [Nat.zero_mul]; exact shift_zero
  | succ k ih => rw [Nat.succ_mul]; exact shift_add ih hd

theorem move_mono {d : ℕ} {v : Cell h} :
    (X : Columns h)^d * monomial n v = monomial (d+n) v := by
  rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul]

theorem move_all {d : ℕ} (hd : shift A h d) {p : Columns h} (hp : p ∈ frame A h) :
    X ^ d * p ∈ frame A h := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨t, ht, rfl⟩ := hp
    rw [product, move_mono]
    exact hd _ (row_mem ht)
  | zero => simp
  | add x y _ _ hx hy =>
    rw [mul_add]
    exact (frame A h).add_mem hx hy
  | smul a x _ hx =>
    rw [mul_smul_comm]
    exact (frame A h).smul_mem _ hx

theorem moves (d : ℕ) :
    (∀ p ∈ frame A h, (X ^ d + X ^ (d+1)) * p ∈ frame A h) ↔
      shift A h d ∧ shift A h (d+1) := by
  constructor
  · intro hm
    have hh {n} {v : Cell h} (hv : v ∈ fiber A h n) :
        monomial (d+n) v + monomial (d+1+n) v ∈ frame A h := by
      have hh := hm _ (mem_fiber.mp hv)
      rwa [add_mul, move_mono, move_mono] at hh
    constructor
    · intro n v hv
      have he : d+1+n ≠ d+n := by omega
      simpa [coeff_monomial, he] using coeff_mem (hh hv) (d+n)
    · intro n v hv
      have he : d+n ≠ d+1+n := by omega
      simpa [coeff_monomial, he] using coeff_mem (hh hv) (d+1+n)
  · rintro ⟨hd, he⟩ p hp
    rw [add_mul]
    exact (frame A h).add_mem (move_all hd hp) (move_all he hp)

theorem shift_realized (hs : shift A h n) : realized A h n := by
  have hz : realized A h 0 := ⟨∅, by simp⟩
  apply necessary
  simpa using hs 0 (full hz (point h))

theorem consecutive {d : ℕ} (hd : 0 < d) (hs : shift A h d)
    (ht : shift A h (d+1)) (hn : d*d ≤ n) : shift A h n := by
  let k := n / d
  let r := n % d
  have hk : d ≤ k := (Nat.le_div_iff_mul_le hd).mpr hn
  have hr : r ≤ k := (Nat.mod_lt n hd).le.trans hk
  have he : (k-r)*d + r*(d+1) = n := by
    calc
      _ = ((k-r)+r)*d + r := by ring
      _ = k*d + r := by rw [Nat.sub_add_cancel hr]
      _ = n := Nat.div_add_mod' n d
  rw [← he]
  exact shift_add (shift_mul hs _) (shift_mul ht _)

end Erdos338.Dilations
