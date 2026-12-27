import BinaryDouble

/-!
Product and descent for the orthogonal sum of two copies of [1,1,u].
Write ω² = ω - u, with conjugate 1 - ω. For α = a + bω, β = c + dω,
X = x + yω and Y = z + wω, the four coordinates below represent
(X conjugate(α) + Y conjugate(β), Yα - Xβ).
-/

namespace Erdos338.Binary.Eisen
set_option autoImplicit false

variable (u : ℤ)

def Q (a b c d : ℤ) := value 1 1 u a b + value 1 1 u c d

def Rep (n : ℤ) : Prop := ∃ a b c d : ℤ, Q u a b c d = n

private def x₁ (a b c d x y z w : ℤ) := x*(a+b)+u*y*b+z*(c+d)+u*w*d
private def x₂ (a b c d x y z w : ℤ) := y*a-x*b+w*c-z*d
private def x₃ (a b c d x y z w : ℤ) := z*a-u*w*b-x*c+u*y*d
private def x₄ (a b c d x y z w : ℤ) := z*b+w*(a+b)-x*d-y*(c+d)

private theorem compose (a b c d x y z w : ℤ) :
    Q u (x₁ u a b c d x y z w) (x₂ a b c d x y z w)
      (x₃ u a b c d x y z w) (x₄ a b c d x y z w) =
    Q u x y z w * Q u a b c d := by
  unfold Q value x₁ x₂ x₃ x₄
  ring

variable {u : ℤ}

theorem rep_mul {n m : ℤ} (h : Rep u n) (g : Rep u m) : Rep u (n*m) := by
  obtain ⟨x,y,z,w,rfl⟩ := h
  obtain ⟨a,b,c,d,rfl⟩ := g
  exact ⟨_,_,_,_,compose u a b c d x y z w⟩

/-- After subtracting k times the original vector, all four coordinates
of the product are multiples of m. The scalar term removed is k*m*p. -/
theorem descend {a b c d x y z w p m l k : ℤ}
    (hm : 0 < m) (h : Q u a b c d = m*p) (g : Q u x y z w = m*l)
    (hx : x ≡ k*a [ZMOD m]) (hy : y ≡ k*b [ZMOD m])
    (hz : z ≡ k*c [ZMOD m]) (hw : w ≡ k*d [ZMOD m]) : Rep u (l*p) := by
  obtain ⟨X,ex⟩ := Int.modEq_iff_add_fac.mp hx.symm
  obtain ⟨Y,ey⟩ := Int.modEq_iff_add_fac.mp hy.symm
  obtain ⟨Z,ez⟩ := Int.modEq_iff_add_fac.mp hz.symm
  obtain ⟨W,ew⟩ := Int.modEq_iff_add_fac.mp hw.symm
  let A := x₁ u a b c d X Y Z W+k*p
  let B := x₂ a b c d X Y Z W
  let C := x₃ u a b c d X Y Z W
  let D := x₄ a b c d X Y Z W
  have ea : x₁ u a b c d x y z w = m*A := by
    calc
      _ = m*x₁ u a b c d X Y Z W + k*Q u a b c d := by
        rw [ex,ey,ez,ew]
        unfold x₁ Q value
        ring
      _ = _ := by rw [h]; unfold A; ring
  have eb : x₂ a b c d x y z w = m*B := by
    rw [ex,ey,ez,ew]
    unfold B x₂
    ring
  have ec : x₃ u a b c d x y z w = m*C := by
    rw [ex,ey,ez,ew]
    unfold C x₃
    ring
  have ed : x₄ a b c d x y z w = m*D := by
    rw [ex,ey,ez,ew]
    unfold D x₄
    ring
  refine ⟨A,B,C,D,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hm.ne')
  calc
    m^2*Q u A B C D = Q u (m*A) (m*B) (m*C) (m*D) := by unfold Q value; ring
    _ = _ := by rw [← ea,← eb,← ec,← ed,compose,h,g]; ring

end Erdos338.Binary.Eisen
