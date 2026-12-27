import BinaryDouble

/-!
Product and descent for the orthogonal sum of two copies of [1,1,2].
Write ω² = ω - 2, with conjugate 1 - ω. For α = a + bω, β = c + dω,
X = x + yω and Y = z + wω, the four coordinates below represent
(X conjugate(α) + Y conjugate(β), Yα - Xβ).
-/

namespace Erdos338.Binary.Seven
set_option autoImplicit false

def Q (a b c d : ℤ) := value 1 1 2 a b + value 1 1 2 c d

def Rep (n : ℤ) : Prop := ∃ a b c d : ℤ, Q a b c d = n

private def x₁ (a b c d x y z w : ℤ) := x*(a+b)+2*y*b+z*(c+d)+2*w*d
private def x₂ (a b c d x y z w : ℤ) := y*a-x*b+w*c-z*d
private def x₃ (a b c d x y z w : ℤ) := z*a-2*w*b-x*c+2*y*d
private def x₄ (a b c d x y z w : ℤ) := z*b+w*(a+b)-x*d-y*(c+d)

private theorem compose (a b c d x y z w : ℤ) :
    Q (x₁ a b c d x y z w) (x₂ a b c d x y z w)
      (x₃ a b c d x y z w) (x₄ a b c d x y z w) =
    Q x y z w * Q a b c d := by
  unfold Q value x₁ x₂ x₃ x₄
  ring

theorem rep_mul {n m : ℤ} (h : Rep n) (g : Rep m) : Rep (n*m) := by
  obtain ⟨x,y,z,w,rfl⟩ := h
  obtain ⟨a,b,c,d,rfl⟩ := g
  exact ⟨_,_,_,_,compose a b c d x y z w⟩

/-- After subtracting k times the original vector, all four coordinates
of the product are multiples of m. The scalar term removed is k*m*p. -/
theorem descend {a b c d x y z w p m l k : ℤ}
    (hm : 0 < m) (h : Q a b c d = m*p) (g : Q x y z w = m*l)
    (hx : x ≡ k*a [ZMOD m]) (hy : y ≡ k*b [ZMOD m])
    (hz : z ≡ k*c [ZMOD m]) (hw : w ≡ k*d [ZMOD m]) : Rep (l*p) := by
  obtain ⟨X,ex⟩ := Int.modEq_iff_add_fac.mp hx.symm
  obtain ⟨Y,ey⟩ := Int.modEq_iff_add_fac.mp hy.symm
  obtain ⟨Z,ez⟩ := Int.modEq_iff_add_fac.mp hz.symm
  obtain ⟨W,ew⟩ := Int.modEq_iff_add_fac.mp hw.symm
  let A := x₁ a b c d X Y Z W+k*p
  let B := x₂ a b c d X Y Z W
  let C := x₃ a b c d X Y Z W
  let D := x₄ a b c d X Y Z W
  have ea : x₁ a b c d x y z w = m*A := by
    calc
      _ = m*x₁ a b c d X Y Z W + k*Q a b c d := by
        rw [ex,ey,ez,ew]
        unfold x₁ Q value
        ring
      _ = _ := by rw [h]; unfold A; ring
  have eb : x₂ a b c d x y z w = m*B := by
    rw [ex,ey,ez,ew]
    unfold B x₂
    ring
  have ec : x₃ a b c d x y z w = m*C := by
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
    m^2*Q A B C D = Q (m*A) (m*B) (m*C) (m*D) := by unfold Q value; ring
    _ = _ := by rw [← ea,← eb,← ec,← ed,compose,h,g]; ring

private theorem parity (x y : ℤ) :
    2 ∣ value 1 1 2 x y ↔ 2 ∣ x ∨ 2 ∣ x+y := by
  rw [← Int.prime_two.dvd_mul]
  have e : value 1 1 2 x y = x*(x+y)+2*y^2 := by unfold value; ring
  have hd : (2 : ℤ) ∣ 2*y^2 := dvd_mul_right _ _
  rw [e]
  omega

/-- Each even binary norm can be divided by the norm of ω or of its conjugate. -/
private theorem divide_one {x y : ℤ} (h : 2 ∣ value 1 1 2 x y) :
    ∃ u v : ℤ, 2 * value 1 1 2 u v = value 1 1 2 x y := by
  rcases (parity x y).mp h with ⟨r,rfl⟩ | ⟨r,hr⟩
  · exact ⟨r+y,-r,by unfold value; ring⟩
  · refine ⟨-y,r,?_⟩
    rw [show x = 2*r-y by omega]
    unfold value
    ring

/-- For two odd binary norms the first entries are odd and the second
entries even. The half-sum and half-difference are therefore integral. -/
theorem halve {n : ℤ} (h : Rep (2*n)) : Rep n := by
  obtain ⟨a,b,c,d,h⟩ := h
  unfold Q at h
  by_cases ha : 2 ∣ value 1 1 2 a b
  · have hc : 2 ∣ value 1 1 2 c d := by omega
    obtain ⟨x,y,hx⟩ := divide_one ha
    obtain ⟨z,w,hz⟩ := divide_one hc
    exact ⟨x,y,z,w,by unfold Q; omega⟩
  have hc : ¬ 2 ∣ value 1 1 2 c d := by omega
  rw [parity] at ha hc
  let x := (a+c)/2
  let y := (b+d)/2
  let z := (a-c)/2
  let w := (b-d)/2
  have e₁ : a = x+z := by unfold x z; omega
  have e₂ : b = y+w := by unfold y w; omega
  have e₃ : c = x-z := by unfold x z; omega
  have e₄ : d = y-w := by unfold y w; omega
  refine ⟨x,y,z,w,?_⟩
  apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
  rw [← h,e₁,e₂,e₃,e₄]
  unfold Q value
  ring

end Erdos338.Binary.Seven
