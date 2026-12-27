import BinaryEisen

/-! Division of the double of the binary norm of discriminant -11.
When the two nonzero residue classes cannot be made equal by conjugation,
a norm-four rotation followed by division by two puts them in the same orbit. -/
namespace Erdos338.Binary.Eisen
set_option autoImplicit false

private theorem matching {u a b c d n : ℤ} (h : Q u a b c d = 2*n)
    (ac : a%2 = c%2) (bd : b%2 = d%2) : Rep u n := by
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

private theorem parity_sq (a : ℤ) : a^2%2 = a%2 := by
  rw [pow_two,Int.mul_emod]
  by_cases h : a%2 = 0
  · simp [h]
  · simp [show a%2 = 1 by omega]

private theorem twins {a b c d n : ℤ} (h : Q 3 a b c d = 2*n)
    (bd : b%2 = d%2) : Rep 3 n := by
  by_cases e : b%2 = 0
  · obtain ⟨v,hv⟩ : 2 ∣ b := by omega
    obtain ⟨w,hw⟩ : 2 ∣ d := by omega
    apply matching h _ bd
    have r : a^2+c^2 = 2*(n-a*v-c*w-6*v^2-6*w^2) := by
      rw [hv,hw] at h
      unfold Q value at h
      linear_combination h
    have ha := parity_sq a
    have hc := parity_sq c
    omega
  by_cases ac : a%2 = c%2
  · exact matching h ac bd
  have g : Q 3 (a+b) (-b) c d = 2*n := by
    rw [← h]
    unfold Q value
    ring
  exact matching g (by omega) (by omega)

private theorem rotate {a b c d n : ℤ} (h : Q 3 a b c d = 2*n)
    (oa : a%2 = 1) (eb : b%2 = 0) (ec : c%2 = 0) (od : d%2 = 1)
    (sel : 4 ∣ 2*b + a - c - d) : Rep 3 n := by
  let x := (a+c+3*d)/2
  let y := (b-c)/2
  let z := (c+3*b)/2
  let w := (d-a-b)/2
  have ex : 2*x = a+c+3*d := by unfold x; omega
  have ey : 2*y = b-c := by unfold y; omega
  have ez : 2*z = c+3*b := by unfold z; omega
  have ew : 2*w = d-a-b := by unfold w; omega
  have r : Q 3 x y z w = 2*n := by
    apply mul_left_cancel₀ (by decide : (4 : ℤ) ≠ 0)
    calc
      _ = Q 3 (2*x) (2*y) (2*z) (2*w) := by unfold Q value; ring
      _ = 4*(2*n) := by
        rw [ex,ey,ez,ew,← h]
        unfold Q value
        ring
  exact twins r (by omega)

private theorem mixed {a b c d n : ℤ} (h : Q 3 a b c d = 2*n)
    (eb : b%2 = 0) (od : d%2 = 1) : Rep 3 n := by
  have oa : a%2 = 1 := by
    have e : (value 1 1 3 a b + value 1 1 3 c d)%2 = 0 := by
      change Q 3 a b c d % 2 = 0
      rw [h]; omega
    unfold value at e
    simp [Int.add_emod, Int.mul_emod, eb, od] at e
    omega
  have one (u v : ℤ) (he : Q 3 a b u v = 2*n) (eu : u%2 = 0) (ov : v%2 = 1) : Rep 3 n := by
    by_cases g : 4 ∣ 2*b+a-u-v
    · exact rotate he oa eb eu ov g
    apply rotate (a := a) (b := b) (c := -u) (d := -v) _ oa eb (by omega) (by omega) (by omega)
    rw [← he]
    unfold Q value
    ring
  by_cases ec : c%2 = 0
  · exact one c d h ec od
  apply one (c+d) (-d) _ (by omega) (by omega)
  rw [← h]
  unfold Q value
  ring

theorem halve11 {n : ℤ} (h : Rep 3 (2*n)) : Rep 3 n := by
  obtain ⟨a,b,c,d,h⟩ := h
  by_cases g : b%2 = d%2
  · exact twins h g
  by_cases eb : b%2 = 0
  · exact mixed h eb (by omega)
  have he : Q 3 c d a b = 2*n := by rw [← h]; unfold Q; ring
  exact mixed he (by omega) (by omega)

end Erdos338.Binary.Eisen
