import BinaryRep
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.IntervalCases

/-!
The descent at two for a primitive binary form with even middle
coefficient. The local calculation works for zero blocks as well.
-/

namespace Erdos338.Binary
open Filter
set_option autoImplicit false

private theorem square16 (x : ℤ) :
    x^2 % 16 = 0 ∨ x^2 % 16 = 1 ∨ x^2 % 16 = 4 ∨ x^2 % 16 = 9 := by
  rw [pow_two,Int.mul_emod]
  have lo : 0 ≤ x % 16 := by omega
  have hi : x % 16 < 16 := by omega
  interval_cases x % 16 <;> decide

private theorem pair16 (x z : ℤ) :
    ((x^2+z^2)%4 = 0 ∨ (x^2+z^2)%4 = 1 ∨ (x^2+z^2)%8 = 2) ∧
    (x^2+z^2)%16 ≠ 12 ∧ (4 ∣ x^2+z^2 → 2 ∣ x ∧ 2 ∣ z) := by
  have hx := square16 x
  have hz := square16 z
  refine ⟨?_,?_,?_⟩
  · omega
  · omega
  · intro h
    exact ⟨Int.prime_two.dvd_of_dvd_pow (n:=2) (by omega),
      Int.prime_two.dvd_of_dvd_pow (n:=2) (by omega)⟩

private theorem pair_vanish {S T d : ℤ}
    (hs : S%4 = 0 ∨ S%4 = 1 ∨ S%8 = 2)
    (ht : T%4 = 0 ∨ T%4 = 1 ∨ T%8 = 2)
    (hs' : S%16 ≠ 12)
    (hd : (d%4 = 1 ∧ 8 ∣ S+d*T) ∨ (d%8 = 2 ∧ 16 ∣ S+d*T)) :
    4 ∣ S ∧ 4 ∣ T := by
  rcases hd with ⟨hd,h⟩|⟨hd,h⟩
  · obtain ⟨r,hr⟩ : 4 ∣ d-1 := by omega
    have e : d = 1+4*r := by omega
    have hu : 4 ∣ d*T-T := ⟨r*T,by rw [e]; ring⟩
    obtain ⟨s,he⟩ : 2 ∣ T := by omega
    have hv : 8 ∣ d*T-T := ⟨r*s,by rw [e,he]; ring⟩
    omega
  · obtain ⟨r,hr⟩ : 8 ∣ d-2 := by omega
    have e : d = 2+8*r := by omega
    have hu : 8 ∣ d*T-2*T := ⟨r*T,by rw [e]; ring⟩
    obtain ⟨s,he⟩ : 2 ∣ T := by omega
    have hv : 16 ∣ d*T-2*T := ⟨r*s,by rw [e,he]; ring⟩
    omega

private theorem complete_even {a t c n x y z w : ℤ}
    (h : value a (2*t) c x y + value a (2*t) c z w = n) :
    (a*x+t*y)^2 + (a*z+t*w)^2 + (a*c-t^2)*(y^2+w^2) = a*n := by
  rw [← h]
  unfold value
  ring

private theorem even_step {a t c n : ℤ} (ha : ¬ 2 ∣ a)
    (hd : ((a*c-t^2)%4 = 1 ∧ 2 ∣ n) ∨ ((a*c-t^2)%8 = 2 ∧ 4 ∣ n))
    (h : RepresentsTwo a (2*t) c (4*n)) :
    RepresentsTwo a (2*t) c n := by
  obtain ⟨x,y,z,w,hxy⟩ := h
  have he := complete_even hxy
  obtain ⟨hs,hs',hs₀⟩ := pair16 (a*x+t*y) (a*z+t*w)
  obtain ⟨ht,_,ht₀⟩ := pair16 y w
  have hp := pair_vanish (d := a*c-t^2) hs ht hs' (by
    rcases hd with ⟨hd,h⟩|⟨hd,h⟩
    · exact Or.inl ⟨hd,he.symm ▸ Int.dvd_mul_of_dvd_right (by omega : 8 ∣ 4*n)⟩
    · exact Or.inr ⟨hd,he.symm ▸ Int.dvd_mul_of_dvd_right (by omega : 16 ∣ 4*n)⟩)
  obtain ⟨hxy',hzw'⟩ := hs₀ hp.1
  obtain ⟨hy,hw⟩ := ht₀ hp.2
  have hx : 2 ∣ x := by
    have h' := Int.dvd_sub hxy' (show 2 ∣ t*y from Int.dvd_mul_of_dvd_right hy)
    rw [add_sub_cancel_right] at h'
    exact (Int.prime_two.dvd_mul.mp h').resolve_left ha
  have hz : 2 ∣ z := by
    have h' := Int.dvd_sub hzw' (show 2 ∣ t*w from Int.dvd_mul_of_dvd_right hw)
    rw [add_sub_cancel_right] at h'
    exact (Int.prime_two.dvd_mul.mp h').resolve_left ha
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  obtain ⟨r,rfl⟩ := hz
  obtain ⟨s,rfl⟩ := hw
  refine ⟨u,v,r,s,?_⟩
  apply mul_left_cancel₀ (by decide : (4 : ℤ) ≠ 0)
  rw [← hxy]
  unfold value
  ring

private theorem descend_multiples {a t c m : ℤ} (hm : 0 < m)
    (cov : ∀ᶠ n : ℕ in Filter.atTop, RepresentsTwo a (2*t) c n)
    (step : ∀ u : ℤ, m ∣ u → RepresentsTwo a (2*t) c (4*u) →
      RepresentsTwo a (2*t) c u) :
    ∀ n : ℕ, RepresentsTwo a (2*t) c (m*(n : ℤ)) := by
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp cov
  have descend (i : ℕ) (u : ℤ) (hu : m ∣ u) (big : (N : ℤ) ≤ 4^i*u) :
      RepresentsTwo a (2*t) c u := by
    induction i generalizing u with
    | zero =>
      rw [pow_zero,one_mul] at big
      have hh := hN u.toNat (by omega)
      rwa [Int.toNat_of_nonneg (by omega : 0 ≤ u)] at hh
    | succ i ih =>
      apply step u hu
      exact ih (4*u) (Int.dvd_mul_of_dvd_right hu)
        (by rwa [pow_succ,mul_assoc] at big)
  intro n
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · exact ⟨0,0,0,0,by simp [value]⟩
  have hp : (N : ℤ) < (4 : ℤ)^N := by
    exact_mod_cast (Nat.lt_pow_self (n := N) (by decide : 1 < 4))
  have hm' := mul_pos hm (Int.natCast_pos.mpr hn)
  exact descend N _ (dvd_mul_right _ _)
    (hp.le.trans (le_mul_of_one_le_right (by omega) (by omega)))

private theorem reject_multiple_four {a t c : ℤ} (ap : 0 < a) (ha : ¬ 2 ∣ a)
    (cov : ∀ᶠ n : ℕ in Filter.atTop, RepresentsTwo a (2*t) c n)
    (hd : 4 ∣ a*c-t^2) : False := by
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp cov
  have hn : N ≤ (4*N+3)*a.toNat :=
    (show N ≤ 4*N+3 by omega).trans (Nat.le_mul_of_pos_right _ (by omega))
  obtain ⟨x,y,z,w,hxy⟩ := hN _ hn
  have he := complete_even hxy
  have hu : 4 ∣ (a*c-t^2)*(y^2+w^2) := Int.dvd_mul_of_dvd_left hd
  have hs : a^2%4 = 1 := by
    rw [pow_two,Int.mul_emod]
    have ho : a%4 = 1 ∨ a%4 = 3 := by omega
    rcases ho with hh|hh <;> rw [hh] <;> decide
  have ht : a*((((4*N+3)*a.toNat : ℕ) : ℤ)) = 4*((N : ℤ)*a^2)+3*a^2 := by
    rw [Int.natCast_mul,Int.toNat_of_nonneg ap.le]
    push_cast
    ring
  rw [ht] at he
  have hr := (pair16 (a*x+t*y) (a*z+t*w)).1
  omega

private theorem leading_odd {a t c : ℤ} (ap : 0 < a) (ha : ¬ 2 ∣ a)
    (cov : ∀ᶠ n : ℕ in Filter.atTop, RepresentsTwo a (2*t) c n)
    (hd : 4 ∣ a*c-t^2 ∨ (a*c-t^2)%4 = 1 ∨ (a*c-t^2)%8 = 2) :
    ((a*c-t^2)%4 = 1 ∧ ∀ n : ℕ, RepresentsTwo a (2*t) c (2*(n : ℤ))) ∨
    ((a*c-t^2)%8 = 2 ∧ ∀ n : ℕ, RepresentsTwo a (2*t) c (4*(n : ℤ))) := by
  rcases hd with hd|hd|hd
  · exact False.elim (reject_multiple_four ap ha cov hd)
  · exact Or.inl ⟨hd,descend_multiples (by decide : (0 : ℤ) < 2) cov
      (fun _ hu => even_step ha (Or.inl ⟨hd,hu⟩))⟩
  · exact Or.inr ⟨hd,descend_multiples (by decide : (0 : ℤ) < 4) cov
      (fun _ hu => even_step ha (Or.inr ⟨hd,hu⟩))⟩

private theorem interchange_two {a b c n : ℤ} (h : RepresentsTwo a b c n) :
    RepresentsTwo c b a n := by
  obtain ⟨x,y,z,w,rfl⟩ := h
  exact ⟨y,x,w,z,by unfold value; ring⟩

/-- All multiples of the corresponding dyadic modulus are represented,
including zero. Primitivity allows either leading coefficient. -/
theorem even_all {a t c : ℤ} (pos : Positive a (2*t) c) (pr : Primitive a (2*t) c)
    (cov : ∀ᶠ n : ℕ in Filter.atTop, RepresentsTwo a (2*t) c n)
    (hd : 4 ∣ a*c-t^2 ∨ (a*c-t^2)%4 = 1 ∨ (a*c-t^2)%8 = 2) :
    ((a*c-t^2)%4 = 1 ∧ ∀ n : ℕ, RepresentsTwo a (2*t) c (2*(n : ℤ))) ∨
    ((a*c-t^2)%8 = 2 ∧ ∀ n : ℕ, RepresentsTwo a (2*t) c (4*(n : ℤ))) := by
  by_cases ha : 2 ∣ a
  · have hc : ¬ 2 ∣ c := by
      intro h
      exact (by decide : (2 : ℤ) ≠ 1) (pr 2 (by decide) ha (dvd_mul_right _ _) h)
    have cp : 0 < c := by
      by_contra! h
      have hn := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 4*a by linarith only [pos.1]) h
      linarith only [hn,pos.2,sq_nonneg (2*t)]
    have cov' : ∀ᶠ n : ℕ in Filter.atTop, RepresentsTwo c (2*t) a n :=
      cov.mono (fun _ h => interchange_two h)
    rw [mul_comm a c] at hd ⊢
    rcases leading_odd cp hc cov' hd with ⟨h,hh⟩|⟨h,hh⟩
    · exact Or.inl ⟨h,fun n => interchange_two (hh n)⟩
    · exact Or.inr ⟨h,fun n => interchange_two (hh n)⟩
  · exact leading_odd pos.1 ha cov hd

theorem even_descent {a t c : ℤ} (pos : Positive a (2*t) c) (pr : Primitive a (2*t) c)
    (cov : ∀ᶠ n : ℕ in Filter.atTop, RepresentsTwo a (2*t) c n)
    (hd : 4 ∣ a*c-t^2 ∨ (a*c-t^2)%4 = 1 ∨ (a*c-t^2)%8 = 2) :
    ((a*c-t^2)%4 = 1 ∧ RepresentsTwo a (2*t) c 2 ∧ RepresentsTwo a (2*t) c 6) ∨
    ((a*c-t^2)%8 = 2 ∧ RepresentsTwo a (2*t) c 4 ∧ RepresentsTwo a (2*t) c 12) := by
  rcases even_all pos pr cov hd with ⟨h,hh⟩|⟨h,hh⟩
  · exact Or.inl ⟨h,hh 1,hh 3⟩
  · exact Or.inr ⟨h,hh 1,hh 3⟩

end Erdos338.Binary
