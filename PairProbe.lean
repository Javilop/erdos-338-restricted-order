import PairParam

/-!
One further gate query distinguishes two ordered candidates whose
sum is a positive power of 32.
-/

set_option autoImplicit false
namespace Erdos338.Four.Pair.Param

private theorem nextPower {n : ℕ} (p : powers n) : powers (32*n) := by
  obtain ⟨i,rfl⟩ := p
  exact ⟨i+1,by rw [Nat.pow_succ 32 (i+1), Nat.mul_comm]⟩

private theorem powerGap {n m : ℕ} (p : powers n) (lo : n < m) (hi : m < 32*n) :
    ¬ powers m := by
  obtain ⟨i,rfl⟩ := p
  rintro ⟨j,rfl⟩
  have ij : i < j := by
    by_contra h
    exact (Nat.not_le.mpr lo) (Nat.pow_le_pow_right (by decide) (by omega))
  have ge : 32^(i+1+1) ≤ 32^(j+1) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.pow_succ 32 (i+1),Nat.mul_comm (32^(i+1)) 32] at ge
  exact (Nat.not_lt.mpr ge) hi

private theorem sizes {x y : ℕ} (hx : 2 ≤ x) (hxy : x < y) (p : powers (x+y)) :
    (17 ≤ y ∧ y ≤ 30) ∨ 512 < y := by
  obtain ⟨i,hi⟩ := p
  by_cases z : i=0
  · rw [z] at hi
    have : x+y=32 := hi
    omega
  · have lower : 1024 ≤ x+y := by
      rw [hi]
      exact Nat.pow_le_pow_right (n:=32) (i:=2) (by decide) (by omega)
    omega

private theorem skip {y z : ℕ} (size : (17 ≤ y ∧ y ≤ 30) ∨ 512 < y)
    (lo : 32*y < z) (hi : z < 63*y) : ¬ ∃ j : ℕ, 0 < j ∧ z=y^j := by
  rintro ⟨j,pos,eq⟩
  rcases size with ⟨a,b⟩ | a
  · by_cases small : j ≤ 2
    · have upper : y^j ≤ 30*y := calc
        _ ≤ y^2 := Nat.pow_le_pow_right (by omega) small
        _ = y*y := Nat.pow_two y
        _ ≤ 30*y := Nat.mul_le_mul_right y b
      omega
    · have lower : 289*y ≤ y^j := calc
        _ ≤ y^2*y := Nat.mul_le_mul_right y (Nat.pow_le_pow_left a 2)
        _ = y^3 := (Nat.pow_succ y 2).symm
        _ ≤ y^j := Nat.pow_le_pow_right (by omega) (by omega)
      omega
  · by_cases one : j=1
    · rw [one,Nat.pow_one] at eq
      omega
    · have lower : 512*y ≤ y^j := calc
        _ ≤ y*y := Nat.mul_le_mul_right y (by omega)
        _ = y^2 := (Nat.pow_two y).symm
        _ ≤ y^j := Nat.pow_le_pow_right (by omega) (by omega)
      omega

/-- At the probe, the shift by x is the next power of 32. The shift
by y lies strictly in the following gap, while the unshifted value
avoids all positive powers of y. -/
theorem probe {x y : ℕ} (hx : 2 ≤ x) (hxy : x < y) (p : powers (x+y)) :
    ¬ gate x (32*(x+y)-x-2) ∧ gate y (32*(x+y)-x-2) := by
  have next := nextPower p
  unfold gate
  rw [show 32*(x+y)-x-2+2=32*(x+y)-x by omega,
      show 32*(x+y)-x+x=32*(x+y) by omega]
  exact ⟨fun h => h.1 next, powerGap next (by omega) (by omega),
    skip (sizes hx hxy p) (by omega) (by omega)⟩

end Erdos338.Four.Pair.Param
