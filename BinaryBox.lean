import BinaryFinite

/-! No assumption about orders is used to recognize the seven reduced forms. -/

namespace Erdos338.Binary
set_option autoImplicit false
variable {a b c x y : ℤ} {n m : ℕ}

theorem box_bound (r : Reduced a b c) (x y : ℤ) :
    a*x^2 + c*y^2 ≤ 2 * value a b c x y := by
  obtain ⟨_,hb,hba,hac⟩ := r
  unfold value
  nlinarith [mul_nonneg (sub_nonneg.mpr hba) (sq_nonneg x),
    mul_nonneg (sub_nonneg.mpr (le_trans hba hac)) (sq_nonneg y),
    mul_nonneg hb (sq_nonneg (x+y))]

theorem square_one (h : x ≠ 0) : 1 ≤ x^2 := by
  rcases (show x ≤ -1 ∨ 1 ≤ x by omega) with x1|x1 <;> nlinarith

theorem height (r : Reduced a b c) (x : ℤ) (hy : y ≠ 0) :
    c ≤ value a b c x y := by
  have B := box_bound r x y
  obtain ⟨ha,hb,hba,hac⟩ := r
  have cy : 0 ≤ c := by omega
  have s := square_one hy
  by_cases e : 2 ≤ y^2
  · nlinarith [mul_nonneg ha.le (sq_nonneg x),
      mul_nonneg cy (sub_nonneg.mpr e)]
  have y1 : y^2 = 1 := by omega
  unfold value
  by_cases hx : x = 0
  · simp [hx,y1]
  have x1 := square_one hx
  nlinarith [mul_nonneg (sub_nonneg.mpr hba) (sq_nonneg x),
    mul_nonneg hb (sq_nonneg (x+y)), mul_nonneg hb (sub_nonneg.mpr x1),
    congrArg (c * ·) y1, congrArg (b * ·) y1]

theorem coord (hs : x^2 ≤ 22) : x ∈ box := by
  have : -4 ≤ x ∧ x ≤ 4 := by
    constructor
    · by_contra! p
      have : x ≤ -5 := by omega
      nlinarith
    · by_contra! p
      have : 5 ≤ x := by omega
      nlinarith
  simp only [box, List.mem_cons, List.not_mem_nil]
  omega

theorem samples_iff (r : Reduced a b c) (hn : n ≤ 11) :
    (n : ℤ) ∈ samples a b c ↔ ∃ x y : ℤ, value a b c x y = n := by
  simp only [samples, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨x,_,y,_,eq⟩
    exact ⟨x,y,eq⟩
  rintro ⟨x,y,eq⟩
  have t := box_bound r x y
  obtain ⟨ha,_,_,hac⟩ := r
  rw [eq] at t
  have xx := mul_nonneg (show 0 ≤ a-1 by omega) (sq_nonneg x)
  have yy := mul_nonneg (show 0 ≤ c-1 by omega) (sq_nonneg y)
  have hx : x^2 ≤ 22 := by nlinarith [sq_nonneg y]
  have hy : y^2 ≤ 22 := by nlinarith [sq_nonneg x]
  exact ⟨x,coord hx,y,coord hy,eq⟩

open scoped Classical

/-- The only information about the set inspected by the test. -/
noncomputable def initial (A : Set ℕ) (m : ℕ) : List ℕ :=
  (List.range (m+1)).filter fun n => decide (n ∈ A)

theorem mem_initial {A : Set ℕ} :
    n ∈ initial A m ↔ n ≤ m ∧ n ∈ A := by
  simp [initial]

theorem read_box (r : Reduced a b c) (hm : m ≤ 11) :
    initial (values a b c) m = visible a b c m := by
  unfold initial visible
  apply List.filter_congr
  intro i hi
  have ii : i ≤ 11 := by simp at hi; omega
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff]
  simp [values,samples_iff r ii]

end Erdos338.Binary
