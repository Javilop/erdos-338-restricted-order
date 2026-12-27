import BinaryPrefix
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.IntervalCases

/-!
For each exceptional form there is a positive seed m and an integer p > 1
such that every pair of values summing to m * (p^2)^k is diagonal.
The statement includes zero values, so it also obstructs singletons.
-/

namespace Erdos338.Binary
set_option autoImplicit false

private def Diagonal (a b c : ℤ) (n : ℕ) : Prop :=
  ∀ x y z w : ℤ, value a b c x y + value a b c z w = n →
    value a b c x y = value a b c z w

private def DividesAll (a b c : ℤ) (p m : ℕ) : Prop :=
  ∀ x y z w : ℤ, ((p : ℤ)^2 * m) ∣ value a b c x y + value a b c z w →
    (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y ∧ (p : ℤ) ∣ z ∧ (p : ℤ) ∣ w

private theorem tower_diagonal {a b c : ℤ} {p m : ℕ}
    (hp : 1 < p) (base : Diagonal a b c m) (step : DividesAll a b c p m) (k : ℕ) :
    Diagonal a b c ((p^2)^k * m) := by
  induction k with
  | zero => simpa only [pow_zero, one_mul] using base
  | succ k ih =>
    intro x y z w h
    rw [pow_succ', mul_assoc, Nat.cast_mul, Nat.cast_pow] at h
    have hm : (m : ℤ) ∣ (((p^2)^k * m : ℕ) : ℤ) := by
      rw [Nat.cast_mul]
      exact dvd_mul_left _ _
    obtain ⟨⟨u,rfl⟩,⟨v,rfl⟩,⟨r,rfl⟩,⟨s,rfl⟩⟩ :=
      step x y z w (by rw [h]; exact mul_dvd_mul_left _ hm)
    have scale (i j : ℤ) :
        value a b c (p*i) (p*j) = (p : ℤ)^2 * value a b c i j := by
      unfold value
      ring
    rw [scale, scale, ← mul_add] at h
    have eq := ih u v r s (mul_left_cancel₀ (pow_ne_zero 2 (by omega : (p : ℤ) ≠ 0)) h)
    rw [scale, scale, eq]

private theorem diagonal_lower {a b c : ℤ} {p m : ℕ}
    (hp : 1 < p) (hm : 0 < m) (base : Diagonal a b c m) (step : DividesAll a b c p m) :
    3 ≤ restrictedOrder (values a b c) := by
  refine le_iInf fun t => le_iInf fun ht => ?_
  change ((3 : ℕ) : ℕ∞) ≤ (t : ℕ∞)
  apply ENat.natCast_le_natCast.mpr
  by_contra! hsmall
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp ht
  have large : N < (p^2)^N * m :=
    (Nat.lt_pow_self (by nlinarith : 1 < p^2)).trans_le (Nat.le_mul_of_pos_right _ hm)
  obtain ⟨S,hs,hc,he⟩ := hN _ large.le
  have hd := tower_diagonal hp base step N
  rcases (show S.card = 0 ∨ S.card = 1 ∨ S.card = 2 by omega) with h|h|h
  · have := Finset.card_eq_zero.mp h
    subst S
    simp only [Finset.sum_empty] at he
    omega
  · obtain ⟨u,rfl⟩ := Finset.card_eq_one.mp h
    obtain ⟨hu,x,y,hxy⟩ := hs u (by simp)
    rw [Finset.sum_singleton] at he
    have h0 : value a b c 0 0 = 0 := by simp [value]
    have := hd x y 0 0 (by rw [hxy,h0,add_zero,he])
    omega
  · obtain ⟨u,v,huv,rfl⟩ := Finset.card_eq_two.mp h
    obtain ⟨_,x,y,hxy⟩ := hs u (by simp)
    obtain ⟨_,z,w,hzw⟩ := hs v (by simp)
    rw [Finset.sum_pair huv] at he
    have := hd x y z w (by rw [hxy,hzw,← Nat.cast_add,he])
    omega

/-- Only the prefix up to the seed is needed, including a zero term. -/
private theorem seed {a b c : ℤ} {m : ℕ} (r : Reduced a b c) (hm : m ≤ 11)
    (test : ∀ i : Fin (m+1), (i.val : ℤ) ∈ samples a b c →
      (m : ℤ) - i.val ∈ samples a b c → (i.val : ℤ) = (m : ℤ) - i.val) :
    Diagonal a b c m := by
  intro x y z w h
  have pos (u v : ℤ) : 0 ≤ value a b c u v := by
    have h1 := mul_nonneg r.1.le (sq_nonneg u)
    have h2 := mul_nonneg (r.1.le.trans r.2.2.2) (sq_nonneg v)
    have h3 := box_bound r u v
    omega
  have p := pos x y
  have q := pos z w
  have mem (u v : ℤ) (hu : value a b c u v ≤ (m : ℤ)) :
      value a b c u v ∈ samples a b c := by
    have ht := Int.toNat_of_nonneg (pos u v)
    have hb : (value a b c u v).toNat ≤ 11 := by omega
    exact ht ▸ (samples_iff r hb).mpr ⟨u,v,ht.symm⟩
  let i : Fin (m+1) := ⟨(value a b c x y).toNat, by omega⟩
  have hi : (i.val : ℤ) = value a b c x y := Int.toNat_of_nonneg p
  have hj : (m : ℤ) - i.val = value a b c z w := by omega
  have hit := test i (by rw [hi]; exact mem x y (by omega))
    (by rw [hj]; exact mem z w (by omega))
  exact hi.symm.trans (hit.trans hj)

/- The odd-prime calculation of BinaryOdd with the original coordinates
retained. A statement asserting existence of a new pair would lose the
information about equality of the two values. -/

private theorem odd_squares {p : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3)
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

private theorem odd_tower {b c : ℤ} {p : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3)
    (hd : (p : ℤ) ∣ 4*c-b^2) (hd2 : ¬ (p : ℤ)^2 ∣ 4*c-b^2) :
    DividesAll 1 b c p 2 := by
  intro x y z w h
  have P := Nat.prime_iff_prime_int.mp hp
  have he : (p : ℤ)^2 ∣ (2*x+b*y)^2 + (2*z+b*w)^2 + (4*c-b^2)*(y^2+w^2) := by
    have H := dvd_trans (dvd_mul_right ((p : ℤ)^2) ((2 : ℕ) : ℤ)) h
    convert dvd_mul_of_dvd_right H (4 : ℤ) using 1
    unfold value
    ring
  have lin := dvd_sub ((dvd_pow_self (p : ℤ) (by decide : 2 ≠ 0)).trans he)
    (dvd_mul_of_dvd_left hd (y^2+w^2))
  rw [add_sub_cancel_right] at lin
  obtain ⟨hu,hv⟩ := odd_squares hp hp3 lin
  have H := dvd_sub he (dvd_add (pow_dvd_pow_of_dvd hu 2) (pow_dvd_pow_of_dvd hv 2))
  rw [add_sub_cancel_left] at H
  obtain ⟨d,e⟩ := hd
  rw [e,pow_two,mul_assoc,mul_dvd_mul_iff_left P.ne_zero] at H
  rw [e,pow_two,mul_dvd_mul_iff_left P.ne_zero] at hd2
  obtain ⟨hy,hw⟩ := odd_squares hp hp3 ((P.dvd_or_dvd H).resolve_left hd2)
  have aux (r s : ℤ) (hlin : (p : ℤ) ∣ 2*r+b*s) (hs : (p : ℤ) ∣ s) :
      (p : ℤ) ∣ r := by
    have hx := dvd_sub hlin (dvd_mul_of_dvd_right hs b)
    rw [add_sub_cancel_right] at hx
    apply (P.dvd_or_dvd hx).resolve_left
    intro ht
    have := Nat.le_of_dvd (by decide : 0 < 2) (show p ∣ 2 by exact_mod_cast ht)
    omega
  exact ⟨aux x y hu hy,hy,aux z w hv hw,hw⟩

private theorem residue16 (x : ℤ) :
    x^2 % 16 = 0 ∨ x^2 % 16 = 1 ∨ x^2 % 16 = 4 ∨ x^2 % 16 = 9 := by
  rw [pow_two,Int.mul_emod]
  have lo : 0 ≤ x % 16 := by omega
  have hi : x % 16 < 16 := by omega
  interval_cases x % 16 <;> decide

private theorem pair16 (x z : ℤ) :
    ((x^2+z^2)%4 = 0 ∨ (x^2+z^2)%4 = 1 ∨ (x^2+z^2)%8 = 2) ∧
    (x^2+z^2)%16 ≠ 12 ∧ (4 ∣ x^2+z^2 → 2 ∣ x ∧ 2 ∣ z) := by
  have hx := residue16 x
  have hz := residue16 z
  refine ⟨?_,?_,?_⟩
  · omega
  · omega
  · intro h
    exact ⟨Int.prime_two.dvd_of_dvd_pow (n:=2) (by omega),
      Int.prime_two.dvd_of_dvd_pow (n:=2) (by omega)⟩

private theorem force_even (x z y w : ℤ)
    (h : 8 ∣ x^2+z^2+5*(y^2+w^2) ∨ 16 ∣ x^2+z^2+10*(y^2+w^2)) :
    2 ∣ x ∧ 2 ∣ y ∧ 2 ∣ z ∧ 2 ∣ w := by
  obtain ⟨hs,he,hs'⟩ := pair16 x z
  obtain ⟨ht,_,ht'⟩ := pair16 y w
  have hd : 4 ∣ x^2+z^2 ∧ 4 ∣ y^2+w^2 := by omega
  exact ⟨(hs' hd.1).1,(ht' hd.2).1,(hs' hd.1).2,(ht' hd.2).2⟩

private theorem form223 : DividesAll 2 2 3 2 4 := by
  intro x y z w h
  norm_num at h
  have he : (x+3*y)^2+(z+3*w)^2+5*(x^2+z^2) =
      3*(value 2 2 3 x y + value 2 2 3 z w) := by
    unfold value
    ring
  obtain ⟨hu,hx,hv,hz⟩ := force_even (x+3*y) (z+3*w) x z
    (Or.inl (by rw [he]; omega))
  omega

/-- None of the seven exceptional forms has restricted order at most two. -/
theorem lower_seven {a b c : ℤ} (h : (a,b,c) ∈ seven) :
    3 ≤ restrictedOrder (values a b c) := by
  simp only [seven,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with h|h|h|h|h|h|h <;> obtain ⟨rfl,rfl,rfl⟩ := h
  · exact diagonal_lower (p := 3) (m := 2) (by decide) (by decide)
      (seed (by unfold Reduced; decide) (by decide) (by decide +kernel))
      (odd_tower (by decide) (by decide) (by decide) (by decide))
  · exact diagonal_lower (p := 3) (m := 2) (by decide) (by decide)
      (seed (by unfold Reduced; decide) (by decide) (by decide +kernel))
      (odd_tower (by decide) (by decide) (by decide) (by decide))
  · exact diagonal_lower (p := 11) (m := 2) (by decide) (by decide)
      (seed (by unfold Reduced; decide) (by decide) (by decide +kernel))
      (odd_tower (by decide) (by decide) (by decide) (by decide))
  · refine diagonal_lower (p := 2) (m := 2) (by decide) (by decide)
      (seed (by unfold Reduced; decide) (by decide) (by decide +kernel)) ?_
    intro x y z w he
    norm_num [value] at he
    exact force_even x z y w (Or.inl (by omega))
  · refine diagonal_lower (p := 2) (m := 8) (by decide) (by decide)
      (seed (by unfold Reduced; decide) (by decide) (by decide +kernel)) ?_
    intro x y z w he
    norm_num [value] at he
    exact force_even x z y w (Or.inr (by omega))
  · exact diagonal_lower (p := 2) (m := 4) (by decide) (by decide)
      (seed (by unfold Reduced; decide) (by decide) (by decide +kernel)) form223
  · refine diagonal_lower (p := 2) (m := 4) (by decide) (by decide)
      (seed (by unfold Reduced; decide) (by decide) (by decide +kernel)) ?_
    intro x y z w he
    norm_num [value] at he
    have hg : (5*y)^2+(5*w)^2+10*(x^2+z^2) =
        5*(2*x^2+5*y^2+(2*z^2+5*w^2)) := by ring
    obtain ⟨hu,hx,hv,hz⟩ := force_even (5*y) (5*w) x z (Or.inr (by rw [hg]; omega))
    omega

end Erdos338.Binary
