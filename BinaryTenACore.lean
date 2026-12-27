import BinaryRep
import BinaryTenPair

/-! A hypothetical failure and the operations preserving it. The first
three entries have one parity and the fourth has the other. Primitivity
will be used only on the starting vector. -/

namespace Erdos338.Binary.TenA
set_option autoImplicit false

structure Ad (a b c d : ℤ) : Prop where
  par : a%2=b%2 ∧ b%2=c%2 ∧ c%2≠d%2
  bad : ¬ RepresentsTwo 1 0 10 (a^2+b^2+c^2+d^2)

variable {a b c d r : ℤ}

theorem Ad.sw (h : Ad a b c d) : Ad b a c d :=
  ⟨by have := h.par; omega, by rw [add_comm (b^2)]; exact h.bad⟩

theorem Ad.bc (h : Ad a b c d) : Ad a c b d :=
  ⟨by have := h.par; omega, by rw [add_right_comm (a^2)]; exact h.bad⟩

theorem Ad.ac (h : Ad a b c d) : Ad c b a d := h.sw.bc.sw

theorem Ad.na (h : Ad a b c d) : Ad (-a) b c d :=
  ⟨by have := h.par; omega, by rw [neg_sq]; exact h.bad⟩

theorem Ad.nb (h : Ad a b c d) : Ad a (-b) c d := h.sw.na.sw
theorem Ad.nc (h : Ad a b c d) : Ad a b (-c) d := h.ac.na.ac
theorem Ad.nd (h : Ad a b c d) : Ad a b c (-d) :=
  ⟨by have := h.par; omega, by rw [neg_sq]; exact h.bad⟩

/-- All signed triples are obtained by permutation and changes of sign. -/
theorem Ad.rot (h : Ad a b c d) {k : ℤ} (he : a+b+c=3*k) :
    Ad (a-2*k) (b-2*k) (c-2*k) d := by
  refine ⟨by have := h.par; omega, ?_⟩
  have e : (a-2*k)^2+(b-2*k)^2+(c-2*k)^2+d^2 = a^2+b^2+c^2+d^2 := by
    calc
      _ = a^2+b^2+c^2+d^2+4*k*(3*k-(a+b+c)) := by ring
      _ = _ := by rw [he, sub_self, mul_zero, add_zero]
  rw [e]
  exact h.bad

theorem Ad.turn (h : Ad a b c d) {k : ℤ} (he : a+b+d=3*k) :
    Ad (a-2*k) (b-2*k) c (d-2*k) := by
  refine ⟨by have := h.par; omega, ?_⟩
  have e : (a-2*k)^2+(b-2*k)^2+c^2+(d-2*k)^2 = a^2+b^2+c^2+d^2 := by
    calc
      _ = a^2+b^2+c^2+d^2+4*k*(3*k-(a+b+d)) := by ring
      _ = _ := by rw [he, sub_self, mul_zero, add_zero]
  rw [e]
  exact h.bad

theorem Ad.hit (h : Ad a b c d) (he : 5 ∣ a-2*b ∨ 5 ∣ a+2*b) : False := by
  have ht : 5 ∣ (a-2*b)*(a+2*b) :=
    he.elim (fun h₁ => Int.dvd_mul_of_dvd_left h₁) (fun h₁ => Int.dvd_mul_of_dvd_right h₁)
  have h5 : 5 ∣ a^2+b^2 := by
    rw [show a^2+b^2=(a-2*b)*(a+2*b)+5*b^2 by ring]
    exact Int.dvd_add ht (dvd_mul_right _ _)
  obtain ⟨z,w,hz⟩ := ten_pair h5 h.par.1
  apply h.bad
  exact ⟨c,z,d,w,by unfold value; rw [hz]; ring⟩

theorem cancel {k : ℕ} {u x : ℤ} (hu : Nat.Coprime 3 u.natAbs)
    (hd : (3:ℤ)^k ∣ u*x) : (3:ℤ)^k ∣ x := by
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_mul] at hd
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow]
  exact (hu.pow_left _).dvd_of_dvd_mul_left hd

theorem all_zero {x : ℤ} (h : ∀ k : ℕ, (3:ℤ)^k ∣ x) : x = 0 := by
  by_contra hn
  have hh := Int.natAbs_dvd_natAbs.mpr (h x.natAbs)
  rw [Int.natAbs_pow] at hh
  exact (Nat.not_lt_of_le (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hh))
    (Nat.lt_pow_self (by decide))

theorem excl (x z : ℤ) (hu : ¬3 ∣ x+z) (hv : ¬3 ∣ x-z) :
    3 ∣ x ↔ ¬3 ∣ z := by
  rcases (show x%3=0 ∨ x%3=1 ∨ x%3=2 by omega) with x0|x0|x0 <;> omega

end Erdos338.Binary.TenA
