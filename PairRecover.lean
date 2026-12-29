import PairParam

/-!
The first two omissions of the parameterized column give two candidates
for the parameter. If the second candidate is correct, the sum of those
two positions is a positive power of 32.
-/

set_option autoImplicit false
namespace Erdos338.Four.Pair.Param

def hole (a x : ℕ) : Prop := 2 ≤ x ∧ ¬ gate a (x-2)

def FirstTwo (a x y : ℕ) : Prop :=
  hole a x ∧ hole a y ∧ x < y ∧ ∀ t, hole a t → t < y → t = x

private theorem selfHole {a : ℕ} (ha : 2 ≤ a) : hole a a := by
  refine ⟨ha, fun ok => ok.2 ⟨1, by decide, ?_⟩⟩
  rw [Nat.pow_one]
  omega

/-- The parameter and its square guarantee at least two omissions. -/
theorem firstTwo {a : ℕ} (ha : 2 ≤ a) : ∃ x y, FirstTwo a x y := by
  classical
  have sq : a < a^2 := by
    have := Nat.pow_lt_pow_right (show 1 < a by omega) (show 1 < 2 by decide)
    rwa [Nat.pow_one] at this
  have hs : hole a (a^2) := by
    refine ⟨by omega, fun ok => ok.2 ⟨2, by decide, ?_⟩⟩
    omega
  have existsFirst : ∃ x, hole a x := ⟨a, selfHole ha⟩
  let x := Nat.find existsFirst
  have hx : hole a x := Nat.find_spec existsFirst
  have least (t : ℕ) (ht : hole a t) : x ≤ t := by
    by_contra small
    exact Nat.find_min existsFirst (show t < x by omega) ht
  have bound := least a (selfHole ha)
  have existsNext : ∃ y, hole a y ∧ x < y := ⟨a^2, hs, by omega⟩
  obtain ⟨hy, xy⟩ := Nat.find_spec existsNext
  refine ⟨x, Nat.find existsNext, hx, hy, xy, ?_⟩
  intro t ht ty
  have low := least t ht
  by_contra ne
  exact Nat.find_min existsNext ty ⟨ht, by omega⟩

/-- Below a, the power-of-a clause cannot cause an omission. -/
private theorem earlySum {a x : ℕ} (hx : hole a x) (early : x < a) :
    powers (x+a) := by
  obtain ⟨low, off⟩ := hx
  by_contra no
  apply off
  unfold gate
  rw [show x-2+2=x by omega]
  refine ⟨no, ?_⟩
  rintro ⟨j, pos, eq⟩
  have h : a^1 ≤ a^j := Nat.pow_le_pow_right (by omega) pos
  rw [Nat.pow_one] at h
  omega

private theorem powerGap {u v : ℕ} (hu : powers u) (hv : powers v) (lt : u < v) :
    32*u ≤ v := by
  obtain ⟨i, rfl⟩ := hu
  obtain ⟨j, rfl⟩ := hv
  have ij : i < j := by
    by_contra bad
    exact (not_le_of_gt lt) (Nat.pow_le_pow_right (by decide) (by omega))
  have gap : (32 : ℕ)^(i+1+1) ≤ 32^(j+1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.pow_succ, Nat.mul_comm] at gap
  exact gap

/-- At most one omission can precede the parameter. -/
theorem candidates {a x y : ℕ} (ha : 2 ≤ a) (h : FirstTwo a x y) :
    a = x ∨ a = y := by
  obtain ⟨hx, hy, xy, first⟩ := h
  rcases lt_trichotomy a y with lt | eq | gt
  · exact Or.inl (first a (selfHole ha) lt)
  · exact Or.inr eq
  · have := powerGap (earlySum hx (by omega : x < a)) (earlySum hy gt) (by omega)
    omega

theorem sumIfSecond {a x y : ℕ} (h : FirstTwo a x y) (eq : a = y) :
    powers (x+y) := by
  subst a
  exact earlySum h.1 h.2.2.1

end Erdos338.Four.Pair.Param
