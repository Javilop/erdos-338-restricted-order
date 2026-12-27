import BinaryPrefix
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.BigOperators.Associated

/-!
For the branch where 32 divides the positive discriminant magnitude,
a unimodular substitution puts the form in a convenient integral chart.
Modulo eight, multiplication by the new odd leading coefficient takes
every represented integer to a square.
-/

namespace Erdos338.Binary
set_option autoImplicit false

variable {a b c : ℤ}

/-- Take for u the product of those prime divisors of the discriminant
magnitude that do not divide c. Each other prime divisor divides b and
cannot divide a by primitivity. -/
private theorem avoiding_primes (pos : Positive a b c) (pr : Primitive a b c) :
    ∃ u : ℤ, IsCoprime (a*u^2+b*u+c) (4*a*c-b^2) := by
  let D := 4*a*c-b^2
  have hd : D ≠ 0 := (sub_pos.mpr pos.2).ne'
  let S := D.natAbs.primeFactors.filter (fun p => ¬ p ∣ c.natAbs)
  let u := ∏ p ∈ S, p
  refine ⟨(u : ℤ), ?_⟩
  rw [Int.isCoprime_iff_gcd_eq_one]
  apply Nat.coprime_of_dvd
  intro p hp hA hD
  have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hAi := Int.natCast_dvd.mpr hA
  have hDi : (p : ℤ) ∣ D := Int.natCast_dvd.mpr hD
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
      apply hpi.dvd_of_dvd_pow (n := 2)
      have h := Int.dvd_sub (show (p : ℤ) ∣ 4*a*c from Int.dvd_mul_of_dvd_right hci) hDi
      dsimp [D] at h
      rwa [sub_sub_cancel] at h
    have ha : (p : ℤ) ∣ a := by
      have h := Int.dvd_sub (Int.dvd_sub hAi hci)
        (show (p : ℤ) ∣ b*(u : ℤ) from Int.dvd_mul_of_dvd_left hb)
      rw [add_sub_cancel_right,add_sub_cancel_right] at h
      exact (hpi.dvd_mul.mp h).resolve_right (fun he => hu (hpi.dvd_of_dvd_pow he))
    exact hp.ne_one (Int.ofNat_inj.mp (pr p (Int.natCast_pos.mpr hp.pos) ha hb hci))
  · have hm : p ∈ S :=
      Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hD,Int.natAbs_ne_zero.mpr hd⟩,hc⟩
    have hu : (p : ℤ) ∣ (u : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem (fun q => q) hm)
    have h₂ : (p : ℤ) ∣ (u : ℤ)^2 := dvd_pow hu (by decide)
    have h := Int.dvd_sub hAi
      (show (p : ℤ) ∣ a*(u : ℤ)^2+b*(u : ℤ) from
        Int.dvd_add (Int.dvd_mul_of_dvd_right h₂) (Int.dvd_mul_of_dvd_right hu))
    rw [add_sub_cancel_left] at h
    exact hc (Int.natCast_dvd.mp h)

private theorem normalize_four (pos : Positive a b c) (pr : Primitive a b c)
    (hd : 32 ∣ 4*a*c-b^2) :
    ∃ A t C d : ℤ, 0 < A ∧ 0 < d ∧ d = A*C-t^2 ∧ IsCoprime A 2 ∧
      IsCoprime A t ∧ 8 ∣ d ∧ values A (2*t) C = values a b c := by
  obtain ⟨u,hu⟩ := avoiding_primes pos pr
  have h₂ : 2 ∣ 4*a*c-b^2 := dvd_trans (by decide : (2 : ℤ) ∣ 32) hd
  have hb : 2 ∣ b := by
    apply Int.prime_two.dvd_of_dvd_pow (n := 2)
    have h := Int.dvd_sub (show 2 ∣ 4*a*c from ⟨2*a*c,by ring⟩) h₂
    rwa [sub_sub_cancel] at h
  obtain ⟨v,rfl⟩ := hb
  let A := a*u^2+(2*v)*u+c
  let t := a*u+v
  let d := A*a-t^2
  have de : 4*a*c-(2*v)^2 = 4*d := by unfold d A t; ring
  have dp : 0 < d := by linarith only [pos.2,de]
  have ap : 0 < A := by
    by_contra! h
    have hn := mul_nonpos_of_nonpos_of_nonneg h pos.1.le
    unfold d at dp
    linarith only [hn,dp,sq_nonneg t]
  refine ⟨A,t,a,d,ap,dp,rfl,hu.of_isCoprime_of_dvd_right h₂,?_,?_,?_⟩
  · obtain ⟨s,r,he⟩ := hu
    refine ⟨s+4*r*a,-4*r*t,?_⟩
    rw [de] at he
    change s*A + r*(4*d) = 1 at he
    rw [← he]
    unfold d
    ring
  · obtain ⟨w,hw⟩ := hd
    exact ⟨w,by linarith only [hw,de]⟩
  · apply Set.ext
    intro n
    constructor
    · rintro ⟨hn,x,y,hxy⟩
      refine ⟨hn,u*x+y,x,?_⟩
      rw [← hxy]
      unfold value A t
      ring
    · rintro ⟨hn,x,y,hxy⟩
      refine ⟨hn,y,x-u*y,?_⟩
      rw [← hxy]
      unfold value A t
      ring

theorem chart_four (pos : Positive a b c) (pr : Primitive a b c)
    (hd : 32 ∣ 4*a*c-b^2) :
    ∃ A t C d : ℤ, 0 < A ∧ 0 < d ∧ d = A*C-t^2 ∧ IsCoprime A 2 ∧
      IsCoprime A t ∧ values A (2*t) C ⊆ values a b c := by
  obtain ⟨A,t,C,d,hA,hd',e,h₂,ht,_,hs⟩ := normalize_four pos pr hd
  exact ⟨A,t,C,d,hA,hd',e,h₂,ht,hs.subset⟩

private theorem sq_bit (x : ℤ) :
    (x^2 % 8 = 0 ∨ x^2 % 8 = 1 ∨ x^2 % 8 = 4) ∧
    (x % 2 = 1 → x^2 % 8 = 1) := by
  have hh : x^2 = (x%4)^2 + 8*((x%4)*(x/4)+2*(x/4)^2) := by
    calc
      x^2 = (x%4+4*(x/4))^2 := congrArg (fun y : ℤ => y^2) (Int.emod_add_mul_ediv x 4).symm
      _ = _ := by ring
  rw [hh,Int.add_mul_emod_self_left]
  have hr : x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 := by omega
  rcases hr with h|h|h|h <;> rw [h] <;> omega

private theorem residue_four {A t C : ℤ} (h : 8 ∣ A*C-t^2)
    {m : ℕ} (hm : m ∈ values A (2*t) C) :
    (A*m)%8 = 0 ∨ (A*m)%8 = 1 ∨ (A*m)%8 = 4 := by
  obtain ⟨_,x,y,hxy⟩ := hm
  obtain ⟨w,hw⟩ := h
  have he : A*m = (A*x+t*y)^2 + 8*(w*y^2) := by
    rw [← hxy,← mul_assoc,← hw]
    unfold value
    ring
  rw [he,Int.add_mul_emod_self_left]
  exact (sq_bit _).1

private theorem sum_four {A t C : ℤ} (h : 8 ∣ A*C-t^2) (s : Multiset ℕ)
    (hs : ∀ x ∈ s, x ∈ values A (2*t) C) :
    ∃ u v k : ℤ, 0 ≤ u ∧ 0 ≤ v ∧ u+v ≤ s.card ∧ A*s.sum = u+4*v+8*k := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0,0,0,by simp⟩
  | @cons x s ih =>
    obtain ⟨u,v,k,hu,hv,hc,he⟩ := ih (fun y hy => hs y (Multiset.mem_cons_of_mem hy))
    have hr := residue_four h (hs x (Multiset.mem_cons_self _ _))
    let l := A*(x : ℤ)/8
    have hl : (A*(x : ℤ))%8+8*l = A*(x : ℤ) := Int.emod_add_mul_ediv _ _
    rw [Multiset.card_cons,Multiset.sum_cons,Int.natCast_add,Int.natCast_add,mul_add,he]
    rcases hr with h₀|h₁|h₄
    · exact ⟨u,v,k+l,hu,hv,by omega,by omega⟩
    · exact ⟨u+1,v,k+l,by omega,hv,by omega,by omega⟩
    · exact ⟨u,v+1,k+l,hu,by omega,by omega,by omega⟩

/-- An odd multiple reduces every represented integer modulo eight to
a square. A residue-seven target therefore needs at least four terms. -/
theorem lower_four (pos : Positive a b c) (pr : Primitive a b c)
    (hd : 32 ∣ 4*a*c-b^2) : 4 ≤ basisOrder (values a b c) := by
  obtain ⟨A,t,C,d,hA,_,rfl,h₂,_,hd',hs⟩ := normalize_four pos pr hd
  rw [← hs]
  apply le_iInf
  intro r
  apply le_iInf
  intro hr
  refine ENat.natCast_le_natCast.mpr (show (4 : ℕ) ≤ r from ?_)
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp hr
  have ha : 0 < A.toNat := by omega
  have hbound : N ≤ (8*N+7)*A.toNat :=
    (show N ≤ 8*N+7 by omega).trans (Nat.le_mul_of_pos_right _ ha)
  obtain ⟨s,hmem,hcard,he⟩ := hN _ hbound
  obtain ⟨u,v,k,hu,hv,hc,hval⟩ := sum_four hd' s hmem
  have hodd : A%2 = 1 := by
    by_contra hn
    obtain ⟨x,y,hxy⟩ := h₂
    have hdiv : 2 ∣ A := by omega
    have h' : (2 : ℤ) ∣ x*A+y*2 := Int.dvd_add
      (Int.dvd_mul_of_dvd_right hdiv) (Int.dvd_mul_of_dvd_right (dvd_refl _))
    rw [hxy] at h'
    exact (by decide : ¬ (2 : ℤ) ∣ 1) h'
  have hsquare := (sq_bit A).2 hodd
  have htarget : A*(s.sum : ℤ) = 8*((N : ℤ)*A^2)+7*A^2 := by
    rw [he,Int.natCast_mul,Int.toNat_of_nonneg hA.le]
    push_cast
    ring
  by_contra! h
  have hvv : v=0 ∨ v=1 ∨ v=2 ∨ v=3 := by omega
  rcases hvv with h₀|h₁|h₂|h₃ <;> omega

end Erdos338.Binary
