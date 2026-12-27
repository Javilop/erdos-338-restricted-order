import BinaryOdd
import BinaryEven
import BinaryEnum

/-! Any eventual cover by two values passes six finite tests after
    choosing the appropriate descent. The tests leave exactly ten
    possible reduced forms. Sufficiency is a separate assertion. -/

namespace Erdos338.Binary
open Filter Multiset
set_option autoImplicit false
variable {a b c : ℤ}

private theorem from_multiset (s : Multiset ℕ) (mem : ∀ z ∈ s, z ∈ values a b c)
    (card : s.card ≤ 2) : RepresentsTwo a b c s.sum := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0,0,0,0,by simp [value]⟩
  | @cons n s _ =>
    obtain ⟨_,u,v,h⟩ := mem n (mem_cons_self _ _)
    induction s using Multiset.induction_on with
    | empty => exact ⟨u,v,0,0,by simp [h,show value a b c 0 0 = 0 by simp [value]]⟩
    | @cons m s _ =>
      obtain ⟨_,x,y,g⟩ := mem m (by simp)
      have e : s = 0 := by
        simp only [card_cons] at card
        exact Multiset.card_eq_zero.mp (by omega)
      exact ⟨u,v,x,y,by simp [h,g,e]⟩

theorem cover_two {t : ℕ} (ht : t ≤ 2) (ho : HasOrder (values a b c) t) :
    ∀ᶠ n : ℕ in atTop, RepresentsTwo a b c n := by
  filter_upwards [ho] with n hn
  obtain ⟨s,h,le,rfl⟩ := hn
  exact from_multiset s h (le.trans ht)

private lemma no_bad_odd {d : ℤ} (pos : 0 < d)
    (none : ¬∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ (p : ℤ) ∣ 4*d) :
    4 ∣ d ∨ d%4 = 1 ∨ d%8 = 2 := by
  have good (x : ℤ) (hx : 0 < x) (le : x ∣ d) : x % 4 ≠ 3 := by
    intro h
    obtain ⟨p,hp,h3,hx'⟩ := prime_three_of_mod hx h
    exact none ⟨p,hp,h3, dvd_mul_of_dvd_right (hx'.trans le) 4⟩
  have := good d pos (dvd_refl _)
  by_cases e : 2 ∣ d
  · obtain ⟨k,hk⟩ := e
    have := good k (by omega) ⟨2,by omega⟩
    omega
  · omega

theorem ten_candidates (r : Reduced a b c) (pr : Primitive a b c)
    (cov : ∀ᶠ n : ℕ in atTop, RepresentsTwo a b c n) :
    (a,b,c) ∈ seven ∨ (a,b,c) ∈ three := by
  have pos : Positive a b c := by
    obtain ⟨ha,hb,hba,hac⟩ := r
    exact ⟨ha, by nlinarith⟩
  apply enum_two r pr
  by_cases ex : ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ (p : ℤ) ∣ 4*a*c-b^2
  · have all := odd_descent pos pr cov ex
    exact Or.inl ⟨all 1 (by decide), all 3 (by decide)⟩
  have be : 2 ∣ b := by
    by_contra hb
    exact ex (prime_three_of_odd pos (by exact ⟨b/2, by omega⟩))
  obtain ⟨t,rfl⟩ := be
  have disc : 4*a*c-(2*t)^2 = 4*(a*c-t^2) := by ring
  rw [disc] at ex
  exact Or.inr ⟨t,rfl,even_descent pos pr cov (no_bad_odd (by nlinarith [pos.2]) ex)⟩

theorem lower_three (r : Reduced a b c) (pr : Primitive a b c)
    (h7 : (a,b,c) ∉ seven) (h3 : (a,b,c) ∉ three) :
    3 ≤ basisOrder (values a b c) := by
  refine le_iInf fun n => le_iInf fun h => ?_
  have hn : 3 ≤ n := by
    by_contra! e
    exact h3 ((ten_candidates r pr (cover_two (by omega) h)).resolve_left h7)
  exact ENat.natCast_le_natCast.mpr hn

end Erdos338.Binary
