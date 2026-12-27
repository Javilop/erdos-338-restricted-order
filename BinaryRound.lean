import BinaryDouble

/-!
Rounding in the plane for the norm x² + xy + 2y². The two nearest
horizontal rows give the covering bound. Near a deep hole, the doubled
point is substantially closer to its next row.
-/

namespace Erdos338.Binary.Seven
set_option autoImplicit false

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

private theorem flip (m b : ℤ) (hb : |b| ≤ m) :
    ∃ t : ℤ, (t = 1 ∨ t = -1) ∧ |b+m*t| = m - |b| := by
  by_cases h : 0 ≤ b
  · refine ⟨-1,Or.inr rfl,?_⟩
    rw [abs_of_nonneg h] at hb ⊢
    rw [mul_neg_one,abs_of_nonpos (by omega : b + -m ≤ 0)]
    omega
  refine ⟨1,Or.inl rfl,?_⟩
  rw [abs_of_neg (by omega : b < 0)] at hb ⊢
  rw [mul_one,abs_of_nonneg (by omega : 0 ≤ b + m)]
  omega

private theorem next_row (m a b : ℤ) (hb : |b| ≤ m) (hz : |2*a+b| ≤ m) :
    ∃ c d : ℤ, c ≡ a [ZMOD m] ∧ d ≡ b [ZMOD m] ∧
      |2*c+d| = m - |2*a+b| ∧ |d| = m - |b| := by
  obtain ⟨s,hs,sz⟩ := flip m (2*a+b) hz
  obtain ⟨t,ht,tb⟩ := flip m b hb
  let k := (s-t)/2
  have hk : 2*k+t = s := by unfold k; omega
  refine ⟨a+m*k,b+m*t,Int.modEq_add_fac_self,Int.modEq_add_fac_self,?_,tb⟩
  have e : 2*(a+m*k)+(b+m*t) = 2*a+b+m*s := by rw [← hk]; ring
  rwa [e]

private theorem norm_sq (a b : ℤ) :
    4 * value 1 1 2 a b = |2*a+b|^2 + 7*|b|^2 := by
  rw [sq_abs,sq_abs]
  unfold value
  ring

private theorem sq_bound {a b : ℤ} (ha : 0 ≤ a) (h : a ≤ b) :
    a^2 ≤ b^2 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ b+a by omega)]

/-- In the narrow outer strip the two estimates agree on v + 7u = 4m. -/
private theorem either_row (m u v : ℤ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hy : 2*u ≤ m) (hz : v ≤ m) :
    7*(v^2 + 7*u^2) ≤ 16*m^2 ∨
    7*((m-v)^2 + 7*(m-u)^2) ≤ 16*m^2 := by
  by_cases h : 7*u ≤ 3*m
  · left
    nlinarith only [sq_bound hv hz, sq_bound (by omega) h]
  have bound : 7*((4*m-7*u)^2 + 7*u^2) ≤ 16*m^2 := by
    nlinarith only [mul_nonneg (by omega : 0 ≤ 7*u-3*m) (by omega : 0 ≤ 4*m-7*u)]
  by_cases h' : v ≤ 4*m-7*u
  · left
    linarith only [bound,sq_bound hv h']
  right
  have e : (7*u-3*m)^2 + 7*(m-u)^2 = (4*m-7*u)^2 + 7*u^2 := by ring
  rw [← e] at bound
  linarith only [bound,sq_bound (by omega : 0 ≤ m-v) (by omega : m-v ≤ 7*u-3*m)]

private theorem doubled (m a b : ℤ) (hm : 0 < m) (hb : 2*|b| ≤ m)
    (hz : |2*a+b| ≤ m) (h : 3*m^2 ≤ 7 * value 1 1 2 a b) :
    ∃ c d : ℤ, c ≡ 2*a [ZMOD m] ∧ d ≡ 2*b [ZMOD m] ∧
      2 * value 1 1 2 c d < m^2 := by
  have pos : 0 < m^2 := by positivity
  have high : 5*m < 16*|b| := by
    by_contra! h'
    have hb' := sq_bound (mul_nonneg (by decide : (0 : ℤ) ≤ 16) (abs_nonneg b)) h'
    have hz' := sq_bound (abs_nonneg _) hz
    nlinarith only [h,hb',hz',norm_sq a b,pos]
  have he : |2*b| = 2*|b| := by rw [abs_mul,abs_of_pos (by decide : (0 : ℤ) < 2)]
  obtain ⟨t,_,ht⟩ := flip m (2*b) (by rwa [he])
  let d := 2*b + m*t
  obtain ⟨c,hc,hc'⟩ := horizontal m (2*a) d hm
  refine ⟨c,d,hc,Int.modEq_add_fac_self,?_⟩
  have hd : 8*|d| ≤ 3*m := by unfold d; rw [ht,he]; omega
  have hd' := sq_bound (mul_nonneg (by decide : (0 : ℤ) ≤ 8) (abs_nonneg d)) hd
  nlinarith only [norm_sq c d,sq_bound (abs_nonneg _) hc',hd',pos]

theorem round_one (m x y : ℤ) (hm : 0 < m) :
    ∃ a b : ℤ, a ≡ x [ZMOD m] ∧ b ≡ y [ZMOD m] ∧
      7 * value 1 1 2 a b ≤ 4*m^2 ∧
      (3*m^2 ≤ 7 * value 1 1 2 a b →
        ∃ c d : ℤ, c ≡ 2*x [ZMOD m] ∧ d ≡ 2*y [ZMOD m] ∧
          2 * value 1 1 2 c d < m^2) := by
  obtain ⟨b,hb,hb'⟩ := centered m y hm
  obtain ⟨a,ha,ha'⟩ := horizontal m x b hm
  have twice (h : 3*m^2 ≤ 7 * value 1 1 2 a b) :
      ∃ c d : ℤ, c ≡ 2*x [ZMOD m] ∧ d ≡ 2*y [ZMOD m] ∧
        2 * value 1 1 2 c d < m^2 := by
    obtain ⟨c,d,hc,hd,hcd⟩ := doubled m a b hm hb' ha' h
    exact ⟨c,d,hc.trans (ha.mul_left 2),hd.trans (hb.mul_left 2),hcd⟩
  by_cases h : 7 * value 1 1 2 a b ≤ 4*m^2
  · exact ⟨a,b,ha,hb,h,twice⟩
  obtain ⟨c,d,hc,hd,hz,hu⟩ := next_row m a b (by omega) ha'
  refine ⟨c,d,hc.trans ha,hd.trans hb,?_,fun _ => twice (by linarith [sq_nonneg m])⟩
  have bound := either_row m |b| |2*a+b| (abs_nonneg _) (abs_nonneg _) hb' ha'
  have f := norm_sq c d
  rw [hz,hu] at f
  rcases bound with H|H
  · exact False.elim (h (by linarith only [norm_sq a b,H]))
  · linarith only [f,H]

end Erdos338.Binary.Seven
