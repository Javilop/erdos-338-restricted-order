import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Elementary proof of the ternary prime obstruction of Haensch and Kane,
Theorem 5.2 of "Almost universal ternary sums of polygonal numbers". -/
namespace Erdos338.Quadratic

private theorem factor_two {n : ℕ} (h : n%3 = 2) :
    ∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧ p%3 = 2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    by_cases h2 : p % 3 = 2
    · exact ⟨p,hp,hpn,h2⟩
    obtain ⟨k,hk⟩ := hpn
    have hk0 : k ≠ 0 := by intro hh; rw [hh,mul_zero] at hk; omega
    have hlt : k < n := by
      rw [hk]
      exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hk0) hp.one_lt
    have h3 : k%3=2 := by
      rw [hk,Nat.mul_mod] at h
      have hh : p%3=0 ∨ p%3=1 := by omega
      rcases hh with hh | hh <;> rw [hh] at h <;> simp at h ; omega
    obtain ⟨q,hq,hqk,hq3⟩ := ih k hlt h3
    exact ⟨q,hq,hk ▸ dvd_mul_of_dvd_right hqk p,hq3⟩

private theorem inert {p : ℕ} (hp : Nat.Prime p) (h3 : p%3=2) {a b : ZMod p}
    (h : a^2-a*b+b^2=0) : a=0 ∧ b=0 := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hn : (3:ZMod p) ≠ 0 := by
    intro he
    have hd := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using he)
    have hle := Nat.le_of_dvd (by decide : 0 < 3) hd
    have ht : p = 2 := by omega
    rw [ht] at hd
    contradiction
  have hcube : a^3 = (-b)^3 := by
    calc
      _ = (-b)^3 + (a+b)*(a^2-a*b+b^2) := by ring
      _ = _ := by rw [h]; ring
  have hs : a^2 = b^2 := by
    have hpow := congrArg (fun z : ZMod p => z^(p/3+1)) hcube
    rw [←pow_mul, ←pow_mul, show 3*(p/3+1)=p+1 by omega, pow_succ, pow_succ,
      ZMod.pow_card, ZMod.pow_card] at hpow
    simpa [pow_two] using hpow
  obtain he|he := sq_eq_sq_iff_eq_or_eq_neg.mp hs
  · rw [he] at h
    have hh : b^2=0 := by simpa [pow_two] using h
    have hb := sq_eq_zero_iff.mp hh
    exact ⟨he.trans hb,hb⟩
  · rw [he] at h
    have hh : 3*b^2=0 := by
      calc
        _ = (-b)^2-(-b)*b+b^2 := by ring
        _ = _ := h
    have hb := sq_eq_zero_iff.mp ((mul_eq_zero.mp hh).resolve_left hn)
    exact ⟨by rw [he,hb,neg_zero],hb⟩

/-- An Eisenstein norm cannot have a coprime factor equal to two modulo three. -/
theorem norm_factor {r q : ℕ} (h : r%3=2) (hc : Nat.Coprime r q) (u v : ℤ)
    (he : (r:ℤ)*q=u^2-u*v+v^2) : False := by
  induction r using Nat.strong_induction_on generalizing u v with
  | ind r ih =>
    obtain ⟨p,hp,hpr,h3⟩ := factor_two h
    have hz : ((u:ZMod p)^2-u*v+v^2)=0 := by
      have hcast := congrArg (fun z : ℤ => (z:ZMod p)) he
      simp only [Int.cast_mul,Int.cast_natCast,Int.cast_sub,Int.cast_add,Int.cast_pow,
        (ZMod.natCast_eq_zero_iff r p).mpr hpr,zero_mul] at hcast
      exact hcast.symm
    obtain ⟨hu,hv⟩ := inert hp h3 hz
    obtain ⟨x,hx⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd u p).mp hu
    obtain ⟨y,hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd v p).mp hv
    have hd : p^2 ∣ r*q := by
      apply Int.natCast_dvd_natCast.mp
      rw [Nat.cast_mul,Nat.cast_pow]
      exact ⟨x^2-x*y+y^2, by rw [he,hx,hy]; ring⟩
    have hd2 : p^2 ∣ r :=
      ((hc.of_dvd_left hpr).pow_left 2).dvd_of_dvd_mul_right hd
    obtain ⟨w,hw⟩ := hd2
    have hw0 : w ≠ 0 := by intro hh; rw [hh,mul_zero] at hw; omega
    have hlt : w < r := by
      rw [hw]
      exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hw0) (one_lt_pow₀ hp.one_lt (by decide))
    have hmod : w%3=2 := by
      rw [hw,Nat.mul_mod,Nat.pow_mod,h3] at h
      simpa using h
    have hc' : Nat.Coprime w q := hc.of_dvd_left (hw ▸ dvd_mul_left w (p^2))
    apply ih w hlt hmod hc' x y
    have hpz : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    apply mul_left_cancel₀ (pow_ne_zero 2 hpz)
    rw [hw,Nat.cast_mul,Nat.cast_pow,hx,hy] at he
    calc
      _ = ((p:ℤ)^2*w)*q := by ring
      _ = _ := he
      _ = _ := by ring

private theorem sq_linear {x : ℤ} (h : x%3=1) :
    x^2%9=(2*x-1)%9 := by
  obtain ⟨k,hk⟩ : (3:ℤ) ∣ x-1 := by omega
  have he : x^2=2*x-1+9*k^2 := by
    have hh := congrArg (fun z : ℤ => z^2) hk
    nlinarith
  omega

private theorem norm_identity {l R P Q X Y Z u v : ℤ}
    (h : X^2+Y^2+Z^2 = 3*l^2) (hr : 3*R=X+Y+Z)
    (hp : 4*P=l+R) (hq : 2*Q=l-R) (hu : 6*u=X-Y) (hv : 6*v=X-Z) :
    P*Q=u^2-u*v+v^2 := by
  have h1 : 72*(u^2-u*v+v^2)=3*(X^2+Y^2+Z^2)-(X+Y+Z)^2 := by
    calc
      _ = 2*((6*u)^2-(6*u)*(6*v)+(6*v)^2) := by ring
      _ = _ := by rw [hu,hv]; ring
  have h2 : 8*(P*Q)=l^2-R^2 := by
    calc
      _ = (4*P)*(2*Q) := by ring
      _ = _ := by rw [hp,hq]; ring
  rw [h,←hr] at h1
  linarith

/-- Both prime obstructions of Haensch and Kane are instances of this statement,
after a possible simultaneous sign change of the three coordinates. -/
theorem prime_obstruction {l : ℕ} (hl : Nat.Prime l) (hl3 : l%3=1)
    {X Y Z : ℤ} (hx : X%3=1) (hy : Y%3=1) (hz : Z%3=1)
    (hx4 : (X+l)%4=0) (hy4 : (Y+l)%4=0) (hz4 : (Z+l)%4=0) :
    X^2+Y^2+Z^2 ≠ 3*(l:ℤ)^2 := by
  intro h
  let R := (X+Y+Z)/3
  have hr : 3*R=X+Y+Z := by dsimp [R]; omega
  have hr3 : R%3=1 := by
    have hx9 := sq_linear hx
    have hy9 := sq_linear hy
    have hz9 := sq_linear hz
    have hl9 := sq_linear (x := (l:ℤ)) (by omega)
    omega
  let P := ((l:ℤ)+R)/4
  let Q := ((l:ℤ)-R)/2
  let u := (X-Y)/6
  let v := (X-Z)/6
  have hp : 4*P=l+R := by dsimp [P]; omega
  have hq : 2*Q=l-R := by dsimp [Q]; omega
  have hu : 6*u=X-Y := by dsimp [u]; omega
  have hv : 6*v=X-Z := by dsimp [v]; omega
  have he := norm_identity h hr hp hq hu hv
  have hl0 := hl.pos
  have h0 : 0 ≤ P*Q := by
    rw [he]
    nlinarith [sq_nonneg u, sq_nonneg v, sq_nonneg (u-v)]
  have hp0 : 0 < P := by
    by_contra hn
    have hpneg : P < 0 := by omega
    have hqpos : 0 < Q := by omega
    exact (not_lt.mpr h0) (mul_neg_of_neg_of_pos hpneg hqpos)
  have hq0 : 0 ≤ Q := by
    by_contra hn
    exact (not_lt.mpr h0) (mul_neg_of_pos_of_neg hp0 (by omega))
  have hpl : P.toNat < l := by omega
  have hcop : Nat.Coprime P.toNat l :=
    (hl.coprime_iff_not_dvd.mpr fun hd =>
      (Nat.not_le.mpr hpl) (Nat.le_of_dvd (by omega) hd)).symm
  have hpq : Q.toNat+2*P.toNat=l := by omega
  have hc : Nat.Coprime P.toNat Q.toNat :=
    (Nat.coprime_add_mul_right_right P.toNat Q.toNat 2).mp (hpq ▸ hcop)
  apply norm_factor (by omega) hc u v
  rwa [Int.toNat_of_nonneg hp0.le,Int.toNat_of_nonneg hq0]

/-- Haensch and Kane, Theorem 5.2(1). -/
theorem haensch_kane_one {l : ℕ} (hl : Nat.Prime l) (hc : l%12=1)
    {X Y Z : ℤ} (hx : X%12=5) (hy : Y%12=5) (hz : Z%12=5) :
    X^2+Y^2+Z^2 ≠ 3*(l:ℤ)^2 := by
  simpa only [neg_sq] using
    (prime_obstruction (X := -X) (Y := -Y) (Z := -Z) hl (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega))

/-- Haensch and Kane, Theorem 5.2(2). -/
theorem haensch_kane_seven {l : ℕ} (hl : Nat.Prime l) (hc : l%12=7)
    {X Y Z : ℤ} (hx : X%12=1) (hy : Y%12=1) (hz : Z%12=1) :
    X^2+Y^2+Z^2 ≠ 3*(l:ℤ)^2 :=
  prime_obstruction hl (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)

end Erdos338.Quadratic
