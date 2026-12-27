import BinarySphere
import Mathlib.Tactic.LinearCombination
namespace Erdos338.Binary.Sphere
open Finset
set_option autoImplicit false

private def ContentOne (v : Vec ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → ¬ ∀ i, (p : ℤ) ∣ v i

private theorem four_nat (n : ℕ) : ∃ v : Vec ℤ, q v = n := by
  obtain ⟨a,b,c,d,h⟩ := Nat.sum_four_squares n
  refine ⟨![(a : ℤ),b,c,d], ?_⟩
  have eq : (a : ℤ)^2 + (b : ℤ)^2 + (c : ℤ)^2 + (d : ℤ)^2 = n := by exact_mod_cast h
  simpa [q, Fin.sum_univ_four] using eq

private lemma dotswap (h : Vec ℤ) (e : Equiv.Perm (Fin 4)) : q (h ∘ e) = q h :=
  Equiv.sum_comp e (fun i => (h i)^2)

private lemma mirror_twice (h v : Vec ℤ) (i : Fin 4) :
    mirror h (mirror h v) i = (q h)^2 * v i := by
  have d : dot h (mirror h v) = q h * dot h v := by
    simp only [dot, mirror, q, Fin.sum_univ_four]
    ring
  change 2 * dot h (mirror h v) * h i - q h * mirror h v i = _
  rw [d,mirror]
  ring

private lemma mirror_divisor {r : ℤ} {h v : Vec ℤ} (hr : ∀ i, r ∣ mirror h v i)
    (i : Fin 4) : r ∣ (q h)^2 * v i := by
  rw [← mirror_twice]
  have dotdiv : r ∣ dot h (mirror h v) :=
    Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (hr j) _
  exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dotdiv 2) (h i))
    (dvd_mul_of_dvd_right (hr i) _)

private lemma sq_factor {r : ℤ} {v : Vec ℤ} (hr : ∀ i, r ∣ v i) : r^2 ∣ q v :=
  Finset.dvd_sum fun i _ => pow_dvd_pow_of_dvd (hr i) 2

private lemma avoid_dot {p : ℕ} (hp : p.Prime) (odd : ¬ (p : ℤ) ∣ 2)
    {v : Vec ℤ} (hv : ContentOne v) :
    ∃ h : Vec ℤ, q h = p ∧ ¬ (p : ℤ) ∣ dot h v := by
  obtain ⟨u,hu⟩ := four_nat p
  obtain ⟨i,hi⟩ := not_forall.mp (hv p hp)
  have PP := Nat.prime_iff_prime_int.mp hp
  have nu : ¬∀ j, (p : ℤ) ∣ u j := by
    intro g
    have div := sq_factor g
    rw [hu] at div
    have le := Int.le_of_dvd (show 0 < (p : ℤ) by exact_mod_cast hp.pos) div
    nlinarith [show 2 ≤ (p : ℤ) by exact_mod_cast hp.two_le]
  obtain ⟨j,hj⟩ := not_forall.mp nu
  let e := Equiv.swap i j
  let w := u ∘ e
  have hw : q w = p := (dotswap _ e).trans hu
  have wi : ¬(p : ℤ) ∣ w i := by simpa [w,e] using hj
  by_cases h : (p : ℤ) ∣ dot w v
  · let z : Vec ℤ := fun t => if t=i then -w t else w t
    have hz : q z = q w := by
      apply Finset.sum_congr rfl
      intro t _
      simp only [z]
      split <;> ring
    have he : dot w v - dot z v = 2 * w i * v i := by
      unfold dot
      rw [← Finset.sum_sub_distrib]
      have aux : ∀ t, w t * v t - z t * v t = if t=i then 2*w i*v i else 0 := by
        intro t
        by_cases hit : t=i
        · subst t
          simp [z]; ring
        simp [z,hit]
      simp_rw [aux]
      simp
    refine ⟨z,hz.trans hw,fun g => ?_⟩
    have div := dvd_sub h g
    rw [he] at div
    exact wi ((PP.dvd_or_dvd ((PP.dvd_or_dvd div).resolve_right hi)).resolve_left odd)
  exact ⟨w,hw,h⟩

private lemma peel_prime {p : ℕ} (hp : p.Prime) (odd : ¬ (p : ℤ) ∣ 2)
    {v : Vec ℤ} (hv : ContentOne v) :
    ∃ z : Vec ℤ, q z = (p : ℤ)^2 * q v ∧ ContentOne z := by
  obtain ⟨h,hh,avoid⟩ := avoid_dot hp odd hv
  refine ⟨mirror h v, by rw [mirror_q,hh],?_⟩
  intro r hr g
  have P := Nat.prime_iff_prime_int.mp hr
  by_cases e : r = p
  · subst r
    have div (i : Fin 4) : (p : ℤ) ∣ h i := by
      have t := g i
      unfold mirror at t
      rw [hh] at t
      have aux := dvd_add t (dvd_mul_right (p : ℤ) (v i))
      rw [sub_add_cancel] at aux
      exact (P.dvd_or_dvd aux).resolve_left (fun f => avoid ((P.dvd_or_dvd f).resolve_left odd))
    apply avoid
    exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left (div i) _
  apply hv r hr
  intro i
  have d := mirror_divisor g i
  rw [hh] at d
  exact (P.dvd_or_dvd d).resolve_left fun x =>
    e ((Nat.prime_dvd_prime_iff_eq hr hp).mp (Int.natCast_dvd_natCast.mp (P.dvd_of_dvd_pow x)))

private theorem primitive_four (n : ℕ) (odd : Odd n) :
    ∃ v : Vec ℤ, q v = n ∧ ContentOne v := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨x,hx⟩ := four_nat n
    by_cases ok : ContentOne x
    · exact ⟨x,hx,ok⟩
    unfold ContentOne at ok
    push Not at ok
    obtain ⟨p,hp,div⟩ := ok
    have d := sq_factor div
    rw [hx,← Nat.cast_pow,Int.natCast_dvd_natCast] at d
    obtain ⟨m,e⟩ := d
    have odd' := Nat.odd_iff.mp odd
    have om : Odd m := by
      apply Nat.odd_iff.mpr
      by_contra f
      have ev : 2 ∣ m := by omega
      have dn : 2 ∣ n := by rw [e]; exact dvd_mul_of_dvd_right ev _
      omega
    have pm : 0 < m := by have := Nat.odd_iff.mp om; omega
    have lt : m < n := by
      rw [e]
      nlinarith [hp.two_le, show 4 ≤ p^2 by nlinarith [hp.two_le]]
    have p2 : ¬ (p : ℤ) ∣ 2 := by
      intro h
      have hh : p ∣ 2 := by exact_mod_cast h
      have pe := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hh
      subst p
      omega
    obtain ⟨y,hy,cy⟩ := ih m lt om
    obtain ⟨z,hz,cz⟩ := peel_prime hp p2 cy
    exact ⟨z,by rw [hz,hy,e,Nat.cast_mul,Nat.cast_pow],cz⟩

private lemma unit_content {v : Vec ℤ} (hv : ContentOne v) :
    ∀ t : ℤ, (∀ i, t ∣ v i) → t ∣ 1 := by
  intro t ht
  by_cases e : t.natAbs = 1
  · rw [← Int.natAbs_dvd,e]
    simp
  obtain ⟨p,hp,pt⟩ := Nat.exists_prime_and_dvd e
  exact False.elim (hv p hp fun i => (Int.natCast_dvd.mpr pt).trans (ht i))

private lemma sqpar (x : ℤ) : x^2%2 = x%2 := by
  rw [pow_two,Int.mul_emod]
  by_cases hx : x%2 = 0
  · simp [hx]
  · simp [show x%2 = 1 by omega]

/-- Every odd target has a primitive four-square representation. The
minority parity is placed last. A reflection of norm p removes a common
factor p at the cost of multiplying the represented number by p². -/
theorem odd_primitive_four (n : ℕ) (odd : Odd n) :
    ∃ a b c d : ℤ, a^2+b^2+c^2+d^2=n ∧ (a%2=b%2 ∧ b%2=c%2 ∧ c%2≠d%2) ∧
      ∀ t : ℤ, t ∣ a → t ∣ b → t ∣ c → t ∣ d → t ∣ 1 := by
  obtain ⟨v,hv,one⟩ := primitive_four n odd
  let a := v 0
  let b := v 1
  let c := v 2
  let d := v 3
  have eq : a^2+b^2+c^2+d^2 = (n : ℤ) := by simpa [q,Fin.sum_univ_four] using hv
  have pr : ∀ t : ℤ, t ∣ a → t ∣ b → t ∣ c → t ∣ d → t ∣ 1 := by
    intro t ta tb tc td
    apply unit_content one
    intro i
    fin_cases i
    · exact ta
    · exact tb
    · exact tc
    · exact td
  have ha := sqpar a
  have hb := sqpar b
  have hc := sqpar c
  have hd := sqpar d
  have hn := Nat.odd_iff.mp odd
  by_cases ab : a%2=b%2
  · by_cases bc : b%2=c%2
    · exact ⟨a,b,c,d,eq,⟨ab,bc,by omega⟩,pr⟩
    exact ⟨a,b,d,c,by linarith only [eq],by omega,fun t A B D C => pr t A B C D⟩
  by_cases ac : a%2=c%2
  · exact ⟨a,c,d,b,by linarith only [eq],by omega,fun t A C D B => pr t A B C D⟩
  exact ⟨b,c,d,a,by linarith only [eq],by omega,fun t B C D A => pr t A B C D⟩

end Erdos338.Binary.Sphere
