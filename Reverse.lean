import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-! A reverse-exponent obstruction for the binary rescue of a four-root target.
The only facts about sums of two squares used here are provided by mathlib. -/
namespace Erdos338.Quadratic

private theorem residue_square (n : ℕ) :
    n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
  rw [Nat.pow_mod]
  have h : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h with h | h | h | h <;> rw [h] <;> decide

private theorem not_binary (d : ℕ) (h : d % 4 = 3) :
    ¬ ∃ x y : ℕ, d = x ^ 2 + y ^ 2 := by
  rintro ⟨x, y, he⟩
  rw [he, Nat.add_mod] at h
  have hx := residue_square x
  have hy := residue_square y
  omega

/-- A number of the form d(e+dt), with d = 3 mod 4 and d coprime to e,
cannot be a sum of two squares. -/
theorem forbid_factor {d : ℕ} (hd : d % 4 = 3) {e : ℤ}
    (hc : Nat.Coprime d e.natAbs) (t : ℤ) :
    ¬ ∃ x y : ℤ, (d:ℤ) * (e+d*t) = x ^ 2 + y ^ 2 := by
  rintro ⟨x, y, he⟩
  let f := (e+d*t).natAbs
  have hn : ∃ a b : ℕ, d * f = a^2 + b^2 := by
    refine ⟨x.natAbs, y.natAbs, ?_⟩
    have hh := congrArg Int.natAbs he
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_add_of_nonneg
      (sq_nonneg x) (sq_nonneg y), Int.natAbs_pow, Int.natAbs_pow] at hh
    exact hh
  apply not_binary d hd
  apply Nat.eq_sq_add_sq_iff.mpr
  intro p hpd hp4
  obtain ⟨hp, hdiv, hd0⟩ := Nat.mem_primeFactors.mp hpd
  have : Fact p.Prime := ⟨hp⟩
  have hf : ¬p ∣ f := by
    intro hpf
    have hpz : (p:ℤ) ∣ e+(d:ℤ)*t := Int.natCast_dvd.mpr hpf
    have hpt : (p:ℤ) ∣ (d:ℤ)*t :=
      dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hdiv) t
    have hpe : (p:ℤ) ∣ e := by simpa using dvd_sub hpz hpt
    have hp1 := Nat.dvd_gcd hdiv (Int.natCast_dvd.mp hpe)
    rw [hc.gcd_eq_one] at hp1
    exact hp.ne_one (Nat.dvd_one.mp hp1)
  have hf0 : f ≠ 0 := by intro hfz; exact hf (hfz ▸ dvd_zero p)
  have hpf : p ∈ (d*f).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_of_dvd_left hdiv f, Nat.mul_ne_zero hd0 hf0⟩
  have hm := Nat.eq_sq_add_sq_iff.mp hn p hpf hp4
  rw [Nat.padicValNat_def, Nat.multiplicity_mul hd0 hf0, multiplicity_eq_zero_of_not_dvd hf,
    add_zero, ←Nat.padicValNat_def] at hm
  exact hm

/-- A single reverse exponent j gives arbitrarily large forward exponents
in the desired progression at which a binary rescue is impossible. -/
theorem reverse_exponent {s B e : ℤ} {d j L : ℕ} (hL : 0 < L)
    (hd : d % 4 = 3) (hc : Nat.Coprime d e.natAbs)
    (hr : s + B*4^j = d*e) (N : ℕ) :
    ∃ k : ℕ, N ≤ k ∧ L ∣ k+j ∧ ¬ ∃ x y : ℤ, s*4^k+B = x^2+y^2 := by
  have hdpos : 0 < d := by omega
  have hphi : 0 < (d^2).totient := Nat.totient_pos.mpr (pow_pos hdpos _)
  let r := L*(N+j+1)
  let P := (d^2).totient * r
  have hr0 : N+j+1 ≤ r := Nat.le_mul_of_pos_left _ hL
  have hp0 : r ≤ P := Nat.le_mul_of_pos_left _ hphi
  let k := P-j
  have hk : k+j=P := by dsimp [k]; omega
  have hodd : Odd d := by exact ⟨d/2, by omega⟩
  have hc4 : Nat.Coprime 4 (d^2) :=
    ((Nat.coprime_two_left.mpr hodd).pow_left 2).pow_right 2
  have hpow : 1 ≡ 4 ^ P [MOD d^2] := by
    simpa [P, pow_mul] using ((Nat.ModEq.pow_totient hc4).pow r).symm
  have hdiv : ((d:ℤ)^2) ∣ (4:ℤ)^P-1 := by
    simpa using Nat.ModEq.dvd hpow
  obtain ⟨q,hq⟩ := hdiv
  refine ⟨k, by omega, ?_, ?_⟩
  · rw [hk]
    exact dvd_mul_of_dvd_right (dvd_mul_right L (N+j+1)) _
  rintro ⟨x,y,hxy⟩
  apply forbid_factor hd hc (s*q)
  refine ⟨2^j*x, 2^j*y, ?_⟩
  have h4 : (4:ℤ)^j = ((2:ℤ)^j)^2 := by
    rw [←pow_mul, Nat.mul_comm, pow_mul]
    rfl
  calc
    (d:ℤ) * (e+d*(s*q)) = d*e + s*(d^2*q) := by ring
    _ = s+B*4^j+s*(4^P-1) := by rw [←hr, ←hq]
    _ = (s*4^k+B)*4^j := by rw [←hk, pow_add]; ring
    _ = (2^j*x)^2 + (2^j*y)^2 := by rw [hxy,h4]; ring

/-- Decompose the integer seen at a reverse exponent as an odd factor 3 mod 4
times a coprime signed power of two. -/
theorem reverse_factor {B : ℤ} {w u j : ℕ}
    (hs : (0 < B ∧ w % 4 = 3) ∨ (B < 0 ∧ w % 4 = 1))
    (hj : u+w+2 ≤ j) :
    ∃ (d : ℕ) (e : ℤ), d % 4 = 3 ∧ Nat.Coprime d e.natAbs ∧
      (2:ℤ)^u * w + B*4^j = d*e := by
  let v := 2*j-u-2
  have hv : w ≤ v := by dsimp [v]; omega
  have h2 : (2:ℤ)^u * (4*2^v) = 4^j := by
    calc
      _ = (2:ℤ)^(u+(2+v)) := by rw [pow_add, pow_add]; rfl
      _ = (2:ℤ)^(2*j) := by congr 1; dsimp [v]; omega
      _ = _ := by rw [pow_mul]; rfl
  have hp : (w:ℤ) < (2:ℤ)^v := by
    have hh := Nat.lt_of_le_of_lt hv Nat.lt_two_pow_self
    exact_mod_cast hh
  let c : ℤ := w + 4*(B*2^v)
  have heq : (2:ℤ)^u * w + B*4^j = c*2^u := by rw [←h2]; dsimp [c]; ring
  have hsign : (0 ≤ c ∧ c%4 = 3) ∨ (c ≤ 0 ∧ (-c)%4 = 3) := by
    rcases hs with ⟨hb,hw⟩ | ⟨hb,hw⟩
    · have hpos : 0 ≤ B * (2:ℤ)^v := mul_nonneg hb.le (by omega)
      left
      dsimp [c]
      omega
    · have hm : B * (2:ℤ)^v ≤ (-1 : ℤ) * 2^v :=
        mul_le_mul_of_nonneg_right (by omega) (by omega)
      right
      dsimp [c]
      omega
  have hodd : c.natAbs % 4 = 3 := by
    rcases hsign with ⟨hc,hr⟩ | ⟨hc,hr⟩
    · have hh := Int.natAbs_of_nonneg hc
      omega
    · have hh := Int.natAbs_of_nonneg (neg_nonneg.mpr hc)
      rw [Int.natAbs_neg] at hh
      omega
  have hcop : Nat.Coprime c.natAbs (2^u) :=
    (Nat.coprime_two_left.mpr ⟨c.natAbs/2, by omega⟩).symm.pow_right u
  rcases hsign with ⟨hc,_⟩ | ⟨hc,_⟩
  · refine ⟨c.natAbs, 2^u, hodd, ?_, ?_⟩
    · simpa only [Int.natAbs_pow, (show Int.natAbs 2 = 2 from rfl)] using hcop
    · rw [Int.natAbs_of_nonneg hc, heq]
  · refine ⟨c.natAbs, -(2^u), hodd, ?_, ?_⟩
    · simpa only [Int.natAbs_neg, Int.natAbs_pow, (show Int.natAbs 2 = 2 from rfl)] using hcop
    · have hh := Int.natAbs_of_nonneg (neg_nonneg.mpr hc)
      rw [Int.natAbs_neg] at hh
      rw [hh, heq, neg_mul_neg]

/-- Every arithmetic progression of exponents contains arbitrarily large
obstructions to representation by two integral squares. -/
theorem binary_escape {B : ℤ} {w u L : ℕ}
    (hs : (0 < B ∧ w % 4 = 3) ∨ (B < 0 ∧ w % 4 = 1))
    (hL : 0 < L) (k₀ N : ℕ) :
    ∃ k : ℕ, N ≤ k ∧ k ≡ k₀ [MOD L] ∧
      ¬ ∃ x y : ℤ, (2:ℤ)^u * w * 4^k+B = x^2+y^2 := by
  let t := k₀+u+w+2
  have ht : t ≤ L*t := Nat.le_mul_of_pos_left _ hL
  let j := L*t-k₀
  have hj : u+w+2 ≤ j := by dsimp [j]; dsimp [t] at *; omega
  have hj0 : k₀+j = L*t := by dsimp [j]; dsimp [t] at *; omega
  obtain ⟨d,e,hd,hc,he⟩ := reverse_factor hs hj
  obtain ⟨k,hk,hkj,hn⟩ := reverse_exponent hL hd hc he N
  refine ⟨k,hk,Nat.ModEq.add_right_cancel' j ?_,hn⟩
  have h0 := Nat.modEq_zero_iff_dvd.mpr (show L ∣ k₀+j by rw [hj0]; exact dvd_mul_right _ _)
  exact (Nat.modEq_zero_iff_dvd.mpr hkj).trans h0.symm

end Erdos338.Quadratic
