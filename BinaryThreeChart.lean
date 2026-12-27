import BinaryChart

/-!
A primitive positive form has an equivalent chart with an odd leading
coefficient coprime to its middle coefficient. The product used for the
even discriminant chart is enlarged to cover the prime two in all cases.
-/

namespace Erdos338.Binary
set_option autoImplicit false

variable {a b c : ℤ}

/-- Include every prime of twice the discriminant magnitude except
the divisors of c. The orientation condition handles the extra prime
two when it divides c but not the discriminant. -/
private theorem avoid_twice (pos : Positive a b c) (pr : Primitive a b c)
    (orient : 2 ∣ c → 2 ∣ a) :
    ∃ u : ℤ, IsCoprime (a*u^2+b*u+c) (2*(4*a*c-b^2)) := by
  let D := 4*a*c-b^2
  have hd : D ≠ 0 := (sub_pos.mpr pos.2).ne'
  have ht : 2*D ≠ 0 := mul_ne_zero (by decide) hd
  let S := (2*D).natAbs.primeFactors.filter (fun p => ¬ p ∣ c.natAbs)
  let u := ∏ p ∈ S, p
  refine ⟨(u : ℤ), ?_⟩
  rw [Int.isCoprime_iff_gcd_eq_one]
  apply Nat.coprime_of_dvd
  intro p hp hA hD
  have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hAi := Int.natCast_dvd.mpr hA
  have hDi : (p : ℤ) ∣ 2*D := Int.natCast_dvd.mpr hD
  by_cases hc : p ∣ c.natAbs
  · have hci : (p : ℤ) ∣ c := Int.natCast_dvd.mpr hc
    have hu : ¬ (p : ℤ) ∣ (u : ℤ) := by
      intro h
      obtain ⟨q,hq,hpq⟩ := (hp.prime.dvd_finsetProd_iff (fun q => q)).mp
        (Int.natCast_dvd_natCast.mp h : p ∣ ∏ q ∈ S, q)
      obtain ⟨hq,hqc⟩ := Finset.mem_filter.mp hq
      have he := ((Nat.dvd_prime (Nat.mem_primeFactors.mp hq).1).mp hpq).resolve_left hp.ne_one
      exact hqc (he ▸ hc)
    have hb : (p : ℤ) ∣ b := by
      rcases hpi.dvd_mul.mp hDi with hp₂|hpD
      · have he : p = 2 := ((Nat.dvd_prime Nat.prime_two).mp
          (Int.natCast_dvd_natCast.mp hp₂)).resolve_left hp.ne_one
        subst p
        have hax : ((2 : ℕ) : ℤ) ∣ a*(u : ℤ)^2 :=
          Int.dvd_mul_of_dvd_left (orient hci)
        have h := Int.dvd_sub (Int.dvd_sub hAi hci) hax
        rw [add_sub_cancel_right,add_sub_cancel_left] at h
        exact (hpi.dvd_mul.mp h).resolve_right hu
      apply hpi.dvd_of_dvd_pow (n := 2)
      have h := Int.dvd_sub (show (p : ℤ) ∣ 4*a*c from Int.dvd_mul_of_dvd_right hci) hpD
      dsimp [D] at h
      rwa [sub_sub_cancel] at h
    have ha : (p : ℤ) ∣ a := by
      have h := Int.dvd_sub (Int.dvd_sub hAi hci)
        (show (p : ℤ) ∣ b*(u : ℤ) from Int.dvd_mul_of_dvd_left hb)
      rw [add_sub_cancel_right,add_sub_cancel_right] at h
      exact (hpi.dvd_mul.mp h).resolve_right (fun he => hu (hpi.dvd_of_dvd_pow he))
    exact hp.ne_one (Int.ofNat_inj.mp (pr p (Int.natCast_pos.mpr hp.pos) ha hb hci))
  · have hm : p ∈ S :=
      Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hD,Int.natAbs_ne_zero.mpr ht⟩,hc⟩
    have hu : (p : ℤ) ∣ (u : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem (fun q => q) hm)
    have h₂ : (p : ℤ) ∣ (u : ℤ)^2 := dvd_pow hu (by decide)
    have h := Int.dvd_sub hAi
      (show (p : ℤ) ∣ a*(u : ℤ)^2+b*(u : ℤ) from
        Int.dvd_add (Int.dvd_mul_of_dvd_right h₂) (Int.dvd_mul_of_dvd_right hu))
    rw [add_sub_cancel_left] at h
    exact hc (Int.natCast_dvd.mp h)

private theorem chart_oriented (pos : Positive a b c) (pr : Primitive a b c)
    (orient : 2 ∣ c → 2 ∣ a) :
    ∃ A B C : ℤ, Positive A B C ∧ IsCoprime A 2 ∧ IsCoprime A B ∧
      4*A*C-B^2 = 4*a*c-b^2 ∧ values A B C ⊆ values a b c := by
  obtain ⟨u,hu⟩ := avoid_twice pos pr orient
  let A := a*u^2+b*u+c
  let B := 2*a*u+b
  have he : 4*A*a-B^2 = 4*a*c-b^2 := by unfold A B; ring
  have hp : B^2 < 4*A*a := by linarith only [pos.2,he]
  have hA : 0 < A := by
    by_contra! h
    have hn := mul_nonpos_of_nonpos_of_nonneg h pos.1.le
    linarith only [hn,hp,sq_nonneg B]
  have h₂ : IsCoprime A 2 := hu.of_isCoprime_of_dvd_right (dvd_mul_right _ _)
  have hc : IsCoprime A (4*a*c-b^2) := hu.of_isCoprime_of_dvd_right (dvd_mul_left _ _)
  refine ⟨A,B,a,⟨hA,hp⟩,h₂,?_,he,?_⟩
  · rw [← he] at hc
    obtain ⟨r,s,e⟩ := hc
    exact ⟨r+4*s*a,-s*B,by rw [← e]; ring⟩
  · rintro n ⟨hn,x,y,hxy⟩
    refine ⟨hn,u*x+y,x,?_⟩
    rw [← hxy]
    unfold value A B
    ring

/-- After possibly interchanging the variables, use the substitution
(x,y) ↦ (u*x+y,x), preserving the discriminant magnitude. -/
theorem three_chart (pos : Positive a b c) (pr : Primitive a b c) :
    ∃ A B C : ℤ, Positive A B C ∧ IsCoprime A 2 ∧ IsCoprime A B ∧
      4*A*C-B^2 = 4*a*c-b^2 ∧ values A B C ⊆ values a b c := by
  by_cases orient : 2 ∣ c → 2 ∣ a
  · exact chart_oriented pos pr orient
  have hrev : 2 ∣ a → 2 ∣ c := by omega
  have pc : 0 < c := by
    by_contra! h
    have hn := mul_nonpos_of_nonneg_of_nonpos pos.1.le h
    linarith only [hn,pos.2,sq_nonneg b]
  have pos' : Positive c b a := ⟨pc,by linarith only [pos.2]⟩
  have pr' : Primitive c b a := fun p hp hc hb ha => pr p hp ha hb hc
  obtain ⟨A,B,C,hp,h₂,hB,he,hs⟩ := chart_oriented pos' pr' hrev
  refine ⟨A,B,C,hp,h₂,hB,by linarith only [he],?_⟩
  intro n hn
  obtain ⟨h,x,y,hxy⟩ := hs hn
  refine ⟨h,y,x,?_⟩
  rw [← hxy]
  unfold value
  ring

end Erdos338.Binary
