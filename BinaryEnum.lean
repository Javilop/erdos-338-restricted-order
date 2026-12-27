import BinaryRep

/-!
Necessary forms in the order-two branch. Two represented targets bound
the coefficients before the finite enumeration. The test allows either
block to vanish, including all representations by one value.
-/

namespace Erdos338.Binary
set_option autoImplicit false

variable {a b c n m : ℤ}

private theorem nonneg_value (r : Reduced a b c) (x y : ℤ) :
    0 ≤ value a b c x y := by
  have B := box_bound r x y
  obtain ⟨ha,_,_,hac⟩ := r
  have hx := mul_nonneg ha.le (sq_nonneg x)
  have hy := mul_nonneg (ha.le.trans hac) (sq_nonneg y)
  omega

private theorem leading_bound (r : Reduced a b c) (x y : ℤ)
    (h : 0 < value a b c x y) : a ≤ value a b c x y := by
  have t := first_bound r (n := (value a b c x y).toNat)
    ⟨by omega,x,y,(Int.toNat_of_nonneg h.le).symm⟩
  omega

private theorem small_square (x : ℤ) (hx : x^2 ≤ 12) :
    x^2 = 0 ∨ x^2 = 1 ∨ x^2 = 4 ∨ x^2 = 9 := by
  have h := coord (x := x) (by omega)
  simp only [box, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num at *

private theorem missing_squares (x z : ℤ) (h : x^2+z^2 ≤ 12) :
    x^2+z^2 ≠ 3 ∧ x^2+z^2 ≠ 6 ∧ x^2+z^2 ≠ 12 := by
  have p := small_square x (by have := sq_nonneg z; omega)
  have q := small_square z (by have := sq_nonneg x; omega)
  omega

private theorem only_squares (r : Reduced a b c) (miss : n < c) (h : RepresentsTwo a b c n) :
    ∃ x z : ℤ, a*(x^2+z^2) = n ∧ x^2+z^2 ≤ n := by
  obtain ⟨x,y,z,w,e⟩ := h
  have px := nonneg_value r x y
  have pz := nonneg_value r z w
  have y0 : y = 0 := by
    by_contra hy
    have := height r x hy
    omega
  have w0 : w = 0 := by
    by_contra hw
    have := height r z hw
    omega
  subst y
  subst w
  simp only [value, mul_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    add_zero, ← mul_add] at e
  refine ⟨x,z,e,?_⟩
  have ha := r.1
  nlinarith [mul_nonneg (show 0 ≤ a-1 by omega) (add_nonneg (sq_nonneg x) (sq_nonneg z))]

/-- The bound works simultaneously for the three target pairs and in
    fact for every integer m between one and four. -/
theorem two_target_bounds (r : Reduced a b c) (pos : 0 < m) (small : m ≤ 4)
    (one : RepresentsTwo a b c m) (triple : RepresentsTwo a b c (3*m)) :
    a ≤ m ∧ c ≤ 3*m := by
  constructor
  · obtain ⟨x,y,z,w,e⟩ := one
    have px := nonneg_value r x y
    have pz := nonneg_value r z w
    by_cases h : 0 < value a b c x y
    · have := leading_bound r x y h
      omega
    · have := leading_bound r z w (by omega)
      omega
  by_contra h
  obtain ⟨x,z,e,le⟩ := only_squares r (by omega) one
  obtain ⟨X,Z,f,lf⟩ := only_squares r (by omega) triple
  have he : X^2+Z^2 = 3*(x^2+z^2) := by
    apply mul_left_cancel₀ r.1.ne'
    rw [f, ← e]
    ring
  have mn : x^2+z^2 ≠ 0 := by
    intro k
    rw [k,mul_zero] at e
    omega
  have := missing_squares x z (by omega)
  have := missing_squares X Z (by omega)
  have := add_nonneg (sq_nonneg x) (sq_nonneg z)
  omega

private theorem coord24 {x : ℤ} (h : x^2 ≤ 24) : x ∈ box := by
  have within : -4 ≤ x ∧ x ≤ 4 := by
    constructor
    · by_contra ht
      nlinarith [show x ≤ -5 by omega]
    · by_contra ht
      nlinarith [show x ≥ 5 by omega]
  simp only [box, List.mem_cons, List.not_mem_nil, or_false]
  omega

private theorem in_samples (r : Reduced a b c) (x y : ℤ)
    (h : value a b c x y ≤ 12) : value a b c x y ∈ samples a b c := by
  have B := box_bound r x y
  obtain ⟨ha,_,_,hac⟩ := r
  have xx := mul_nonneg (show 0 ≤ a-1 by omega) (sq_nonneg x)
  have yy := mul_nonneg (show 0 ≤ c-1 by omega) (sq_nonneg y)
  have hx : x^2 ≤ 24 := by nlinarith [sq_nonneg y]
  have hy : y^2 ≤ 24 := by nlinarith [sq_nonneg x]
  simp only [samples, List.mem_flatMap, List.mem_map]
  exact ⟨x,coord24 hx,y,coord24 hy,rfl⟩

private def smallTwo (a b c n : ℤ) : Bool :=
  let s := samples a b c
  s.any fun x => s.contains (n-x)

private theorem smallTwo_iff (r : Reduced a b c) (hn : n ≤ 12) :
    smallTwo a b c n = true ↔ RepresentsTwo a b c n := by
  simp only [smallTwo, List.any_eq_true, List.contains_iff_mem]
  constructor
  · intro h
    simp only [samples, List.mem_flatMap, List.mem_map] at h
    obtain ⟨s,⟨x,_,y,_,e⟩,z,_,w,_,f⟩ := h
    exact ⟨x,y,z,w,by omega⟩
  rintro ⟨x,y,z,w,e⟩
  have px := nonneg_value r x y
  have pz := nonneg_value r z w
  refine ⟨_,in_samples r x y (by omega),?_⟩
  rw [show n - value a b c x y = value a b c z w by omega]
  exact in_samples r z w (by omega)

set_option synthInstance.maxSize 512 in
/-- The non-universal candidates use discriminant tests on 4ac-b²
    directly. The factor 3 check discards [3,0,6]. -/
private theorem finite_two :
    ∀ (i : Fin 4) (j : Fin 5) (k : Fin 12),
    let a : ℤ := i.val + 1
    let b : ℤ := j.val
    let c : ℤ := k.val + 1
    b ≤ a → a ≤ c → ¬(3 ∣ a ∧ 3 ∣ b ∧ 3 ∣ c) →
    (a,b,c) ∈ seven ∨ (a,b,c) ∈ three ∨
      ((a ≤ 1 → 3 < c) ∧
       (a ≤ 2 → c ≤ 6 → (4*a*c-b^2)%16 = 4 → smallTwo a b c 6 = false) ∧
       ((4*a*c-b^2)%32 = 8 → smallTwo a b c 4 = false ∨ smallTwo a b c 12 = false)) := by
  decide +kernel

/-- The order-two targets force one of the ten candidate forms. -/
theorem enum_two {a b c : ℤ} (r : Reduced a b c) (pr : Primitive a b c)
    (tests : (RepresentsTwo a b c 1 ∧ RepresentsTwo a b c 3) ∨
      ∃ t : ℤ, b = 2*t ∧
        (((a*c-t^2)%4 = 1 ∧ RepresentsTwo a b c 2 ∧ RepresentsTwo a b c 6) ∨
         ((a*c-t^2)%8 = 2 ∧ RepresentsTwo a b c 4 ∧ RepresentsTwo a b c 12))) :
    (a,b,c) ∈ seven ∨ (a,b,c) ∈ three := by
  have bounds : a ≤ 4 ∧ c ≤ 12 := by
    rcases tests with ⟨p,q⟩|⟨t,_,⟨_,p,q⟩|⟨_,p,q⟩⟩
    · have h := two_target_bounds r (by decide : (0:ℤ) < 1) (by decide) p q
      omega
    · have h := two_target_bounds r (by decide : (0:ℤ) < 2) (by decide) p q
      omega
    · exact two_target_bounds r (by decide : (0:ℤ) < 4) (by decide) p q
  have ⟨ha,hb,hba,hac⟩ := r
  let i : Fin 4 := ⟨(a-1).toNat, by omega⟩
  let j : Fin 5 := ⟨b.toNat, by omega⟩
  let k : Fin 12 := ⟨(c-1).toNat, by omega⟩
  have h := finite_two i j k
  dsimp only at h
  rw [show (i.val : ℤ)+1 = a by dsimp [i]; omega,
      show (j.val : ℤ) = b by dsimp [j]; omega,
      show (k.val : ℤ)+1 = c by dsimp [k]; omega] at h
  have no3 : ¬(3 ∣ a ∧ 3 ∣ b ∧ 3 ∣ c) := by
    rintro ⟨x,y,z⟩
    have := pr 3 (by decide) x y z
    omega
  rcases h hba hac no3 with s|s|⟨one,two,four⟩
  · exact Or.inl s
  · exact Or.inr s
  exfalso
  rcases tests with ⟨p,q⟩|⟨t,bt,⟨d,p,q⟩|⟨d,p,q⟩⟩
  · obtain ⟨x,y⟩ := two_target_bounds r (by decide : (0:ℤ) < 1) (by decide) p q
    exact (one x).not_ge y
  · obtain ⟨x,y⟩ := two_target_bounds r (by decide : (0:ℤ) < 2) (by decide) p q
    have disc : 4*a*c-b^2 = 4*(a*c-t^2) := by rw [bt]; ring
    have fail := two x y (by omega)
    have pass := (smallTwo_iff r (by decide : (6:ℤ) ≤ 12)).mpr q
    simp [pass] at fail
  · have disc : 4*a*c-b^2 = 4*(a*c-t^2) := by rw [bt]; ring
    have fail := four (by omega)
    have pass := (smallTwo_iff r (by decide : (4:ℤ) ≤ 12)).mpr p
    have pass' := (smallTwo_iff r (by decide : (12:ℤ) ≤ 12)).mpr q
    simp [pass,pass'] at fail

end Erdos338.Binary
