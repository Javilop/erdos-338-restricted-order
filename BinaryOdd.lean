import BinaryRep
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-! Descent for the sum of two copies of a primitive integral binary form
at a prime divisor of the discriminant congruent to three modulo four. -/

namespace Erdos338.Binary
set_option autoImplicit false

private theorem factor_three {d : ℕ} (hm : d % 4 = 3) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ p ∣ d := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show d ≠ 1 by omega)
    by_cases h3 : p % 4 = 3
    · exact ⟨p, hp, h3, hd⟩
    obtain ⟨k, rfl⟩ := hd
    have hk : k % 4 = 3 := by
      rw [Nat.mul_mod] at hm
      rcases (show p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 by omega) with e | e | e <;>
        rw [e] at hm <;> omega
    have hlt : k < p*k := by
      have hk0 : 0 < k := by omega
      nlinarith [hp.two_le]
    obtain ⟨q, hq, hq3, hqk⟩ := ih k hlt hk
    exact ⟨q, hq, hq3, dvd_mul_of_dvd_right hqk p⟩

theorem prime_three_of_mod {D : ℤ} (hD : 0 < D) (hm : D % 4 = 3) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ (p : ℤ) ∣ D := by
  obtain ⟨p, hp, h3, hd⟩ := factor_three (show D.toNat % 4 = 3 by omega)
  refine ⟨p, hp, h3, ?_⟩
  rw [← Int.toNat_of_nonneg hD.le]
  exact_mod_cast hd

theorem prime_three_of_odd {a b c : ℤ} (pos : Positive a b c) (hb : Odd b) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ (p : ℤ) ∣ 4*a*c-b^2 := by
  apply prime_three_of_mod (sub_pos.mpr pos.2)
  have := Int.sq_emod_four_eq_one_of_odd hb
  rw [mul_assoc (4 : ℤ)]
  omega

private theorem sq_pair {p : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3)
    {x y : ℤ} (h : (p : ℤ) ∣ x^2 + y^2) : (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y := by
  let _ : Fact p.Prime := ⟨hp⟩
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd (x^2 + y^2) p).mpr h
  push_cast at he
  have he' : (x : ZMod p)^2 = -(y : ZMod p)^2 := eq_neg_of_add_eq_zero_left he
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · by_contra hx
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq hx he' hp3
  · by_contra hy
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hy he' hp3

private theorem square_identity {a b c x y z w n : ℤ}
    (h : value a b c x y + value a b c z w = n) :
    4*a*n = (2*a*x+b*y)^2 + (2*a*z+b*w)^2 + (4*a*c-b^2)*(y^2+w^2) := by
  rw [← h]
  unfold value
  ring

private theorem linear_pair {p : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3)
    {a b c x y z w n : ℤ} (hd : (p : ℤ) ∣ 4*a*c-b^2)
    (h : value a b c x y + value a b c z w = n) (hn : (p : ℤ) ∣ n) :
    (p : ℤ) ∣ 2*a*x+b*y ∧ (p : ℤ) ∣ 2*a*z+b*w := by
  apply sq_pair hp hp3
  have he := dvd_sub (dvd_mul_of_dvd_right hn (4*a)) (dvd_mul_of_dvd_left hd (y^2+w^2))
  rw [square_identity h, add_sub_cancel_right] at he
  exact he

private theorem not_two {p : ℕ} (hp3 : p % 4 = 3) : ¬ (p : ℤ) ∣ 2 := by
  intro hd
  have hp := Nat.le_of_dvd (by decide : 0 < 2) (show p ∣ 2 by exact_mod_cast hd)
  omega

/-- A represented multiple of p with valuation one rules out a second
factor p in the discriminant. -/
private theorem discr_exact {a b c : ℤ} {p : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3)
    (hd : (p : ℤ) ∣ 4*a*c-b^2) (ha : ¬ (p : ℤ) ∣ a)
    (cov : ∀ᶠ n : ℕ in Filter.atTop, RepresentsTwo a b c n) :
    ¬ (p : ℤ)^2 ∣ 4*a*c-b^2 := by
  intro hd2
  have P := Nat.prime_iff_prime_int.mp hp
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp cov
  have hlarge : N ≤ p*(p*N+1) :=
    ((Nat.le_mul_of_pos_left N hp.pos).trans (Nat.le_succ _)).trans
      (Nat.le_mul_of_pos_left _ hp.pos)
  obtain ⟨x, y, z, w, h⟩ := hN _ hlarge
  push_cast at h
  obtain ⟨hu, hv⟩ := linear_pair hp hp3 hd h (dvd_mul_right _ _)
  have he := dvd_add (dvd_add (pow_dvd_pow_of_dvd hu 2) (pow_dvd_pow_of_dvd hv 2))
    (dvd_mul_of_dvd_left hd2 (y^2+w^2))
  rw [← square_identity h, pow_two,
    show 4*a*((p : ℤ)*(p*N+1)) = p*(4*a*(p*N+1)) by ring,
    mul_dvd_mul_iff_left P.ne_zero] at he
  rcases P.dvd_or_dvd he with h4a | h1
  · have h4 : (p : ℤ) ∣ 4 := (P.dvd_or_dvd h4a).resolve_right ha
    rw [show (4 : ℤ) = 2^2 by decide] at h4
    exact not_two hp3 (P.dvd_of_dvd_pow h4)
  · apply P.not_dvd_one
    simpa only [add_sub_cancel_left] using dvd_sub h1 (dvd_mul_right (p : ℤ) (N : ℤ))

private theorem down_one {a b c : ℤ} {p : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3)
    (hd : (p : ℤ) ∣ 4*a*c-b^2) (hd2 : ¬ (p : ℤ)^2 ∣ 4*a*c-b^2) (ha : ¬ (p : ℤ) ∣ a)
    {m : ℤ} (h : RepresentsTwo a b c ((p : ℤ)^2*m)) :
    RepresentsTwo a b c m := by
  have P := Nat.prime_iff_prime_int.mp hp
  obtain ⟨x, y, z, w, he⟩ := h
  obtain ⟨hu, hv⟩ := linear_pair hp hp3 hd he
    (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) m)
  have H := dvd_sub (dvd_mul_of_dvd_right (dvd_mul_right ((p : ℤ)^2) m) (4*a))
    (dvd_add (pow_dvd_pow_of_dvd hu 2) (pow_dvd_pow_of_dvd hv 2))
  rw [square_identity he, add_sub_cancel_left] at H
  obtain ⟨d, hd'⟩ := hd
  rw [hd', pow_two, mul_assoc, mul_dvd_mul_iff_left P.ne_zero] at H
  rw [hd', pow_two, mul_dvd_mul_iff_left P.ne_zero] at hd2
  obtain ⟨hy, hw⟩ := sq_pair hp hp3 ((P.dvd_or_dvd H).resolve_left hd2)
  have aux (r s : ℤ) (hlin : (p : ℤ) ∣ 2*a*r+b*s) (hs : (p : ℤ) ∣ s) :
      (p : ℤ) ∣ r := by
    have H' := dvd_sub hlin (dvd_mul_of_dvd_right hs b)
    rw [add_sub_cancel_right] at H'
    exact (P.dvd_or_dvd H').resolve_left (fun h2a =>
      (P.dvd_or_dvd h2a).elim (not_two hp3) ha)
  obtain ⟨x', rfl⟩ := aux x y hu hy
  obtain ⟨z', rfl⟩ := aux z w hv hw
  obtain ⟨y', rfl⟩ := hy
  obtain ⟨w', rfl⟩ := hw
  refine ⟨x', y', z', w', ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 P.ne_zero)
  rw [← he]
  unfold value
  ring

private theorem odd_unit {a b c : ℤ} {p : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3)
    (hd : (p : ℤ) ∣ 4*a*c-b^2) (ha : ¬ (p : ℤ) ∣ a)
    (cov : ∀ᶠ n : ℕ in Filter.atTop, RepresentsTwo a b c n) :
    ∀ n : ℕ, 0 < n → RepresentsTwo a b c n := by
  have hd2 := discr_exact hp hp3 hd ha cov
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp cov
  intro n hn
  have descend (k : ℕ) :
      RepresentsTwo a b c ((p^2)^k * n : ℕ) → RepresentsTwo a b c n := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro h
      apply ih
      apply down_one hp hp3 hd hd2 ha
      rw [pow_succ', mul_assoc] at h
      simpa only [Nat.cast_mul, Nat.cast_pow] using h
  apply descend N
  apply hN
  have hp2 : 1 < p^2 := by nlinarith [hp.two_le]
  exact (Nat.lt_pow_self hp2).le.trans (Nat.le_mul_of_pos_right _ hn)

private theorem rep_swap {a b c n : ℤ} (h : RepresentsTwo a b c n) :
    RepresentsTwo c b a n := by
  obtain ⟨x, y, z, w, he⟩ := h
  refine ⟨y, x, w, z, ?_⟩
  rw [← he]
  unfold value
  ring

/-- At a prime 3 mod 4 dividing the discriminant, eventual representation
implies representation of every positive integer. The descent itself applies
to any primitive integral form, regardless of its signature. -/
theorem odd_descent {a b c : ℤ} (pos : Positive a b c) (pr : Primitive a b c)
    (cov : ∀ᶠ n : ℕ in Filter.atTop, RepresentsTwo a b c n)
    (ex : ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ (p : ℤ) ∣ 4*a*c-b^2) :
    ∀ n : ℕ, 0 < n → RepresentsTwo a b c n := by
  obtain ⟨_, _⟩ := pos
  obtain ⟨p, hp, hp3, hd⟩ := ex
  by_cases ha : (p : ℤ) ∣ a
  · have hc : ¬ (p : ℤ) ∣ c := by
      intro hpc
      have hbb := dvd_sub (dvd_mul_of_dvd_right hpc (4*a)) hd
      rw [sub_sub_cancel] at hbb
      have hb := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hbb
      have := pr p (by exact_mod_cast hp.pos) ha hb hpc
      omega
    have hd' : (p : ℤ) ∣ 4*c*a-b^2 := by
      rw [show 4*c*a = 4*a*c by ring]
      exact hd
    intro n hn
    exact rep_swap (odd_unit hp hp3 hd' hc (cov.mono (fun _ h => rep_swap h)) n hn)
  · exact odd_unit hp hp3 hd ha cov

end Erdos338.Binary
