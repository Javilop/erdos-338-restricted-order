import BinaryFive
import Mathlib.Data.Int.ModEq

/-! Reflection in a vector supported on a triple. The admissibility condition
is vacuous for the first form and prescribes the two parity blocks for the second. -/

namespace Erdos338.Binary.Five
set_option autoImplicit false

def Ad (P : Prop) (n a b c d : ℤ) : Prop :=
  a^2+b^2+c^2+d^2=n ∧ (P → Mixed a b c d)

def Bad (P : Prop) (n : ℤ) : Prop :=
  ∀ ⦃a b c d : ℤ⦄, Ad P n a b c d → ¬Cross a b c d

variable {P : Prop} {n a b c d e : ℤ}

theorem Ad.sw (h : Ad P n a b c d) : Ad P n b a c d := by
  refine ⟨?_, fun hp => ?_⟩
  · rw [add_comm (b^2)]
    exact h.1
  · have := h.2 hp
    unfold Mixed at *
    omega

theorem Ad.ex (h : Ad P n a b c d) : Ad P n c d a b := by
  refine ⟨?_, fun hp => ?_⟩
  · rw [← h.1]
    ring
  · have := h.2 hp
    unfold Mixed at *
    omega

theorem Ad.sw' (h : Ad P n a b c d) : Ad P n a b d c := h.ex.sw.ex

theorem Ad.na (h : Ad P n a b c d) : Ad P n (-a) b c d := by
  refine ⟨?_, fun hp => ?_⟩
  · rw [← h.1]
    ring
  · have := h.2 hp
    unfold Mixed at *
    omega

theorem Ad.nb (h : Ad P n a b c d) : Ad P n a (-b) c d := h.sw.na.sw
theorem Ad.nc (h : Ad P n a b c d) : Ad P n a b (-c) d := h.ex.na.ex
theorem Ad.nd (h : Ad P n a b c d) : Ad P n a b c (-d) := h.ex.nb.ex

/-- Reflect the first triple, then negate that triple. -/
theorem Ad.rot (h : Ad P n a b c d) {k : ℤ} (he : a+b+c=3*k) :
    Ad P n (2*k-a) (2*k-b) (2*k-c) d := by
  refine ⟨?_, fun hp => ?_⟩
  · calc
      _ = a^2+b^2+c^2+d^2 + 4*k*(3*k-(a+b+c)) := by ring
      _ = n := by rw [he, sub_self, mul_zero, add_zero, h.1]
  · have := h.2 hp
    unfold Mixed at *
    omega

/-- Put the signs back after reflecting in (+,−,+,0). -/
theorem Ad.plus (h : Ad P n a b c d) {k : ℤ} (he : a-b+c=3*k) :
    Ad P n (a-2*k) (b+2*k) (c-2*k) d := by
  have H := (h.nb.rot (show a + -b + c = 3*k by omega)).na.nc
  convert H using 1 <;> omega

/-- Put the signs back after reflecting in (+,−,−,0). -/
theorem Ad.minus (h : Ad P n a b c d) {k : ℤ} (he : a-b-c=3*k) :
    Ad P n (a-2*k) (b+2*k) (c+2*k) d := by
  have H := (h.nb.nc.rot (show a + -b + -c = 3*k by omega)).na
  convert H using 1 <;> omega

theorem hit {x y : ℤ} (h : 5 ∣ x-2*y ∨ 5 ∣ x+2*y) : 5 ∣ x^2+y^2 := by
  have ht : 5 ∣ (x-2*y)*(x+2*y) :=
    h.elim (fun h₁ => Int.dvd_mul_of_dvd_left h₁) (fun h₁ => Int.dvd_mul_of_dvd_right h₁)
  rw [show x^2+y^2 = (x-2*y)*(x+2*y)+5*y^2 by ring]
  exact Int.dvd_add ht (dvd_mul_right _ _)

theorem Ad.hit (h : Ad P n a b c d) (bad : Bad P n)
    (hx : 5 ∣ a-2*c ∨ 5 ∣ a+2*c) : False :=
  bad h (.inl (Five.hit hx))

theorem cancel2 (i x : ℤ) (hi : Odd i) (hd : i ∣ 2*x) : i ∣ x := by
  obtain ⟨m, hm⟩ := hi
  have hh := Int.dvd_sub (dvd_mul_right i x) (Int.dvd_mul_of_dvd_right (b := m) hd)
  rw [show i*x-m*(2*x)=x by rw [hm]; ring] at hh
  exact hh

theorem lift2 (k : ℕ) {x : ℤ} (hd : (3:ℤ)^k ∣ 2*x) : (3:ℤ)^k ∣ x :=
  cancel2 _ _ ((show Odd (3:ℤ) from ⟨1, rfl⟩).pow) hd

theorem all_zero {x : ℤ} (h : ∀ k : ℕ, (3:ℤ)^k ∣ x) : x = 0 := by
  by_contra hn
  have hh := Int.natAbs_dvd_natAbs.mpr (h x.natAbs)
  rw [Int.natAbs_pow] at hh
  exact (Nat.not_lt_of_le (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hh))
    (Nat.lt_pow_self (by decide))

end Erdos338.Binary.Five
