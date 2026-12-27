import BinaryTenABase

/-! Lifting the equality of the two like entries. Work simultaneously over
all residue profiles with the third coordinate divisible by five. -/

namespace Erdos338.Binary.TenA
set_option autoImplicit false

variable {a b c d r : ℤ}

def Tail (d r : ℤ) := d%5=0 ∨ d%5=r ∨ d%5=(2*r)%5

def DX (k : ℕ) :=
  ∀ ⦃a b c d r : ℤ⦄, Ad a b c d → a%5=r → b%5=r → c%5=0 → Tail d r →
    (3:ℤ)^k ∣ a-b

/-- If the first two entries differ by a multiple of 3^k both before and
after a reflection in (1,−1,±1), the signed sum gains a power of three. -/
theorem gain {k : ℕ} {u : ℤ} (he : a-b+c=3*u)
    (h : (3:ℤ)^k ∣ a-b) (h' : (3:ℤ)^k ∣ a-2*u- -(-b-2*u)) :
    (3:ℤ)^(k+1) ∣ a-b+c := by
  have H := Int.dvd_sub h h'
  rw [show a-b-(a-2*u- -(-b-2*u))=4*u by ring] at H
  rw [he,pow_succ']
  exact mul_dvd_mul_left _ (cancel (by decide) H)

theorem both {k : ℕ} {x y : ℤ} (h : (3:ℤ)^k ∣ x+y) (h' : (3:ℤ)^k ∣ x-y) :
    (3:ℤ)^k ∣ x := by
  have H := Int.dvd_add h h'
  rw [show x+y+(x-y)=2*x by ring] at H
  exact cancel (by decide) H

theorem slotC {k : ℕ} (ih : DX k) (h : Ad a b c d) (ha : a%5=r)
    (hb : b%5=r) (hc : c%5=0) (hd : Tail d r) (he : 3 ∣ a-b) (hz : 3 ∣ c) :
    (3:ℤ)^(k+1) ∣ a-b+c := by
  obtain ⟨u,hu⟩ := Int.dvd_add he hz
  have H := (h.nb.rot (show a+ -b+c=3*u by omega)).nb
  exact gain hu (ih h ha hb hc hd) (ih H (by omega) (by omega) (by omega) hd)

theorem slotD {k : ℕ} (ih : DX k) (h : Ad a b c d) (ha : a%5=r)
    (hb : b%5=r) (hc : c%5=0) (hd : d%5=0) (he : 3 ∣ a-b) (hz : 3 ∣ d) :
    (3:ℤ)^(k+1) ∣ a-b+d := by
  obtain ⟨u,hu⟩ := Int.dvd_add he hz
  have H := (h.nb.turn (show a+ -b+d=3*u by omega)).nb
  exact gain hu (ih h ha hb hc (.inl hd))
    (ih H (r:=r) (by omega) (by omega) hc (.inl (by omega)))

/-- For X₁ reflect one nonzero entry against the two others, then exchange
the two like entries. Their new differences determine the next digit. -/
theorem mix1 (h : Ad a b c d) (ha : a%5=r) (hc : c%5=0)
    (hd : d%5=r) {u : ℤ} (hu : a-c-d=3*u) :
    Ad (a-2*u) b (c+2*u) (d+2*u) ∧ (a-2*u)%5=r ∧ (c+2*u)%5=0 ∧ (d+2*u)%5=r := by
  have H := (h.nc.nd.bc.turn (show a+ -c+ -d=3*u by omega)).bc.nc.nd
  refine ⟨?_,by omega,by omega,by omega⟩
  convert H using 1 <;> omega

/-- In X₂ the zero slot changes position and the fourth sign must be
reversed to restore the normalized profile. -/
theorem mix2 (h : Ad a b c d) (ha : a%5=r) (hc : c%5=0)
    (hd : d%5=(2*r)%5) {u : ℤ} (hu : a-c-d=3*u) :
    Ad (c+2*u) b (a-2*u) (-(d+2*u)) ∧ (c+2*u)%5=r ∧ (a-2*u)%5=0 ∧
      (-(d+2*u))%5=(2*r)%5 := by
  have H := (h.nc.nd.bc.turn (show a+ -c+ -d=3*u by omega)).bc.nc.ac
  refine ⟨?_,by omega,by omega,by omega⟩
  convert H using 1 <;> omega

end Erdos338.Binary.TenA
