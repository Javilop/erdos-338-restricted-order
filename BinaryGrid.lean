import BinaryEisen
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-! A simultaneous approximation for the two long coordinates of the
norm of discriminant -11. We partition each circle into 19 cells.
On each closed cell pair, one of the first five multiples has
squared distance at most 65/361 from the integer lattice. -/
namespace Erdos338.Binary.Eisen
set_option autoImplicit false

private def lim (k i : ℤ) : ℤ :=
  let r := k*i%19
  min (r+k) (max (19-r) (r+k-19))

set_option maxHeartbeats 800000 in
private theorem grid : ∀ i j : Fin 19, ∃ t : Fin 5,
    (lim ((t.val : ℤ)+1) i.val)^2+(lim ((t.val : ℤ)+1) j.val)^2 ≤ 65 := by
  decide +kernel

private theorem cell (m b : ℤ) (hm : 0 < m) :
    ∃ i : Fin 19, ∀ k : ℤ, 1 ≤ k → ∃ y : ℤ,
      y ≡ k*b [ZMOD m] ∧ 19*|y| ≤ lim k i.val * m := by
  let s := b%m
  have sm : 0 ≤ s := Int.emod_nonneg _ hm.ne'
  have sl : s < m := Int.emod_lt_of_pos _ hm
  let i := 19*s/m
  have h0 : 0 ≤ i := Int.ediv_nonneg (by omega) hm.le
  have h1 : i < 19 := (Int.ediv_lt_iff_lt_mul hm).mpr (by omega)
  refine ⟨⟨i.toNat,by omega⟩,?_⟩
  intro k hk
  rw [Int.toNat_of_nonneg h0]
  have z : i*m ≤ 19*s ∧ 19*s < (i+1)*m := by
    have e := Int.emod_add_mul_ediv (19*s) m
    have a := Int.emod_nonneg (19*s) hm.ne'
    have g := Int.emod_lt_of_pos (19*s) hm
    unfold i
    rw [add_mul,one_mul,mul_comm (19*s/m)]
    omega
  let u := k*s - m*(k*i/19)
  let r := k*i%19
  have hu : u ≡ k*b [ZMOD m] :=
    Int.sub_modulus_mul_modEq_iff.mpr ((Int.mod_modEq b m).mul_left k)
  have he : 19*u = r*m + k*(19*s-i*m) := by
    unfold u r
    linear_combination -m*(Int.emod_add_mul_ediv (k*i) 19)
  have hr : 0 ≤ r := Int.emod_nonneg _ (by decide)
  have lo : r*m ≤ 19*u := by
    rw [he]
    exact le_add_of_nonneg_right (mul_nonneg (by omega) (by linarith only [z.1]))
  have hi : 19*u ≤ (r+k)*m := by
    rw [he,add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (by linarith only [z.2]) (by omega)) _
  have un : 0 ≤ u := by linarith only [lo,mul_nonneg hr hm.le]
  change ∃ y, y ≡ k*b [ZMOD m] ∧ 19*|y| ≤ min (r+k) (max (19-r) (r+k-19))*m
  rcases le_total (r+k) (max (19-r) (r+k-19)) with h|h
  · exact ⟨u,hu,by rw [abs_of_nonneg un, min_eq_left h]; exact hi⟩
  refine ⟨u-m, Int.sub_modulus_modEq_iff.mpr hu,?_⟩
  rw [min_eq_right h]
  rcases le_total m u with hmu|hmu
  · rw [abs_of_nonneg (by omega : 0 ≤ u-m)]
    exact le_trans (by linarith only [hi] : 19*(u-m) ≤ (r+k-19)*m)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hm.le)
  · rw [abs_of_nonpos (by omega : u-m ≤ 0)]
    exact le_trans (by linarith only [lo] : 19* -(u-m) ≤ (19-r)*m)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hm.le)

private theorem sq_transfer {y L m : ℤ} (h : 19*|y| ≤ L*m) :
    361*y^2 ≤ L^2*m^2 := by
  have a : 0 ≤ 19*|y| := by positivity
  have g := mul_self_le_mul_self a h
  rw [← sq,← sq,mul_pow,mul_pow,sq_abs] at g
  norm_num at g
  exact g

theorem long_pair (m b d : ℤ) (hm : 0 < m) :
    ∃ k y w : ℤ, 1 ≤ k ∧ k ≤ 5 ∧ y ≡ k*b [ZMOD m] ∧ w ≡ k*d [ZMOD m] ∧
      11*(y^2+w^2) < 2*m^2 := by
  obtain ⟨i,hi⟩ := cell m b hm
  obtain ⟨j,hj⟩ := cell m d hm
  obtain ⟨t,ht⟩ := grid i j
  let k := (t.val : ℤ)+1
  obtain ⟨y,hy,yl⟩ := hi k (by unfold k; omega)
  obtain ⟨w,hw,wl⟩ := hj k (by unfold k; omega)
  refine ⟨k,y,w,by unfold k; omega, by unfold k; omega,hy,hw,?_⟩
  have sum : 361*(y^2+w^2) ≤ 65*m^2 := by
    apply le_trans _ (mul_le_mul_of_nonneg_right ht (sq_nonneg m))
    rw [add_mul,mul_add]
    exact add_le_add (sq_transfer yl) (sq_transfer wl)
  linarith only [sum, sq_pos_of_pos hm]

private theorem centered (m y : ℤ) (hm : 0 < m) :
    ∃ b : ℤ, b ≡ y [ZMOD m] ∧ 2 * |b| ≤ m := by
  have hlo := Int.emod_nonneg y hm.ne'
  have hhi := Int.emod_lt_of_pos y hm
  by_cases h : 2 * (y % m) ≤ m
  · exact ⟨y % m, Int.mod_modEq y m, by rwa [abs_of_nonneg hlo]⟩
  refine ⟨y % m - m, Int.sub_modulus_modEq_iff.mpr (Int.mod_modEq y m), ?_⟩
  rw [abs_of_neg (by omega : y % m - m < 0)]
  omega

private theorem horizontal (m x b : ℤ) (hm : 0 < m) :
    ∃ a : ℤ, a ≡ x [ZMOD m] ∧ |2*a+b| ≤ m := by
  obtain ⟨z,hz,hbound⟩ := centered (2*m) (2*x+b) (by omega)
  obtain ⟨t,ht⟩ := Int.modEq_iff_add_fac.mp hz
  refine ⟨x-m*t, Int.sub_modulus_mul_modEq_iff.mpr (Int.ModEq.refl _), ?_⟩
  rw [show 2*(x-m*t)+b = z by linarith]
  omega


private lemma sq_le_abs {x m : ℤ} (h : |x| ≤ m) : x^2 ≤ m^2 := by
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) h 2

private lemma horizontal11 {x y z w m : ℤ} (h : |2*x+y| ≤ m) (g : |2*z+w| ≤ m)
    (bound : 11*(y^2+w^2) < 2*m^2) : Q 3 x y z w < m^2 := by
  unfold Q value
  linarith only [sq_le_abs h,sq_le_abs g,bound]

theorem round_big (m a b c d : ℤ) (hm : 0 < m) :
    ∃ k x y z w : ℤ, 1 ≤ k ∧ k ≤ 5 ∧
      x ≡ k*a [ZMOD m] ∧ y ≡ k*b [ZMOD m] ∧ z ≡ k*c [ZMOD m] ∧ w ≡ k*d [ZMOD m] ∧
      Q 3 x y z w < m^2 := by
  obtain ⟨k,y,w,hk,lk,hy,hw,bd⟩ := long_pair m b d hm
  obtain ⟨x,hx,xb⟩ := horizontal m (k*a) y hm
  obtain ⟨z,hz,zb⟩ := horizontal m (k*c) w hm
  exact ⟨k,x,y,z,w,hk,lk,hx,hy,hz,hw,horizontal11 xb zb bd⟩

theorem round_small3 (m a b c d : ℤ) (hm : 0 < m) :
    ∃ x y z w : ℤ, x ≡ a [ZMOD m] ∧ y ≡ b [ZMOD m] ∧ z ≡ c [ZMOD m] ∧
      w ≡ d [ZMOD m] ∧ Q 1 x y z w < m^2 := by
  obtain ⟨y,hy,yl⟩ := centered m b hm
  obtain ⟨w,hw,wl⟩ := centered m d hm
  obtain ⟨x,hx,xb⟩ := horizontal m a y hm
  obtain ⟨z,hz,zb⟩ := horizontal m c w hm
  refine ⟨x,y,z,w,hx,hy,hz,hw,?_⟩
  have yy := sq_le_abs (x := 2*y) (m := m) (by rwa [abs_mul,abs_of_pos (by decide : (0 : ℤ) < 2)])
  have ww := sq_le_abs (x := 2*w) (m := m) (by rwa [abs_mul,abs_of_pos (by decide : (0 : ℤ) < 2)])
  unfold Q value
  linarith only [sq_le_abs xb, sq_le_abs zb, yy, ww, sq_pos_of_pos hm]

theorem val_congr {u m x y a b : ℤ} (hx : x ≡ a [ZMOD m]) (hy : y ≡ b [ZMOD m]) :
    value 1 1 u x y ≡ value 1 1 u a b [ZMOD m] := by
  unfold value
  simp only [one_mul]
  exact ((hx.pow 2).add (hx.mul hy)).add ((hy.pow 2).mul_left u)

private lemma at3 {x y : ℤ} (hx : |2*x+y| ≤ 3) (hy : 2*|y| ≤ 3) :
    value 1 1 3 x y = 0 ∨ value 1 1 3 x y = 1 ∨
    value 1 1 3 x y = 3 ∨ value 1 1 3 x y = 5 := by
  rw [abs_le] at hx
  have py := le_abs_self y
  have ny := neg_le_abs y
  have yl : -1 ≤ y := by omega
  have yh : y ≤ 1 := by omega
  interval_cases y <;> (have hh : -2 ≤ x := by omega) <;>
    (have ht : x ≤ 2 := by omega) <;> interval_cases x <;> norm_num [value] at *

theorem round_mod3 (a b c d : ℤ) (h : 3 ∣ Q 3 a b c d) :
    ∃ x y z w : ℤ, x ≡ a [ZMOD 3] ∧ y ≡ b [ZMOD 3] ∧
      z ≡ c [ZMOD 3] ∧ w ≡ d [ZMOD 3] ∧ Q 3 x y z w < 3^2 := by
  obtain ⟨y,hy,yl⟩ := centered 3 b (by decide)
  obtain ⟨w,hw,wl⟩ := centered 3 d (by decide)
  obtain ⟨x,hx,xb⟩ := horizontal 3 a y (by decide)
  obtain ⟨z,hz,zb⟩ := horizontal 3 c w (by decide)
  refine ⟨x,y,z,w,hx,hy,hz,hw,?_⟩
  have g : 3 ∣ Q 3 x y z w := ((val_congr hx hy).add (val_congr hz hw)).dvd_iff.mpr h
  have xh := at3 xb yl
  have zh := at3 zb wl
  unfold Q at g ⊢
  norm_num
  omega

private lemma at5 {x y : ℤ} (hx : |2*x+y| ≤ 5) (hy : 2*|y| ≤ 5) :
    value 1 1 3 x y ≤ 15 ∧ (|y| ≤ 1 → value 1 1 3 x y ≤ 9) := by
  rw [abs_le] at hx
  have py := le_abs_self y
  have ny := neg_le_abs y
  have yl : -2 ≤ y := by omega
  have yh : y ≤ 2 := by omega
  have xl : -3 ≤ x := by omega
  have xh : x ≤ 3 := by omega
  interval_cases y <;> interval_cases x <;> norm_num [value] at *

theorem round_mod5 (a b c d : ℤ) :
    ∃ k x y z w : ℤ, (k = 1 ∨ k = 2) ∧ x ≡ k*a [ZMOD 5] ∧ y ≡ k*b [ZMOD 5] ∧
      z ≡ k*c [ZMOD 5] ∧ w ≡ k*d [ZMOD 5] ∧ Q 3 x y z w < 5^2 := by
  obtain ⟨y,hy,yl⟩ := centered 5 b (by decide)
  obtain ⟨w,hw,wl⟩ := centered 5 d (by decide)
  obtain ⟨x,hx,xb⟩ := horizontal 5 a y (by decide)
  obtain ⟨z,hz,zb⟩ := horizontal 5 c w (by decide)
  by_cases sm : |y| ≤ 1 ∨ |w| ≤ 1
  · have xh := at5 xb yl
    have zh := at5 zb wl
    refine ⟨1,x,y,z,w,.inl rfl,by simpa,by simpa,by simpa,by simpa,?_⟩
    unfold Q
    norm_num
    omega
  have shift : ∀ a t : ℤ, t ≡ a [ZMOD 5] → |t| = 2 →
      ∃ r : ℤ, r ≡ 2*a [ZMOD 5] ∧ |r| ≤ 1 := by
    intro u t h ht
    obtain ⟨r,hr,rl⟩ := centered 5 (2*t) (by decide)
    refine ⟨r,hr.trans (h.mul_left 2),?_⟩
    have := hr.dvd
    have py := le_abs_self r
    have ny := neg_le_abs r
    apply abs_le.mpr
    rcases (abs_eq (by decide : (0 : ℤ) ≤ 2)).mp ht with h|h <;> omega
  obtain ⟨v,hv,vl⟩ := shift b y hy (by omega)
  obtain ⟨s,hs,sl⟩ := shift d w hw (by omega)
  obtain ⟨u,hu,ub⟩ := horizontal 5 (2*a) v (by decide)
  obtain ⟨r,hr,rb⟩ := horizontal 5 (2*c) s (by decide)
  refine ⟨2,u,v,r,s,.inr rfl,hu,hv,hr,hs,?_⟩
  have uh := (at5 ub (by omega)).2 vl
  have rh := (at5 rb (by omega)).2 sl
  unfold Q
  norm_num
  omega

end Erdos338.Binary.Eisen
