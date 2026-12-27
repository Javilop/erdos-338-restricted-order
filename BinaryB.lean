import BinaryZero

/-! Case B. Three entries have the same residue and one vanishes mod 5. -/

namespace Erdos338.Binary.Five
set_option autoImplicit false

variable {P : Prop} {n a b c d r : ℤ}

theorem excl (x z : ℤ) (hu : ¬3 ∣ x+z) (hv : ¬3 ∣ x-z) :
    3 ∣ x ↔ ¬3 ∣ z := by
  rcases (show x%3=0 ∨ x%3=1 ∨ x%3=2 by omega) with x0|x0|x0 <;> omega

private theorem eq3_of_B {a b c d : ℤ}
    (hab : 3 ∣ a+b ↔ ¬3 ∣ d) (hac : 3 ∣ a+c ↔ ¬3 ∣ d)
    (hbc : 3 ∣ b+c ↔ ¬3 ∣ d) (hu : ¬3 ∣ a-b+c) (hv : ¬3 ∣ b-a+c) :
    3 ∣ a-b ∧ 3 ∣ a-c ∧ 3 ∣ d := by
  by_cases hd : 3 ∣ d
  · have H := mt hab.mp (not_not.mpr hd)
    have H' := mt hac.mp (not_not.mpr hd)
    have H'' := mt hbc.mp (not_not.mpr hd)
    clear hab hac hbc
    rcases (show a%3=0 ∨ a%3=1 ∨ a%3=2 by omega) with x0|x0|x0 <;>
      rcases (show b%3=0 ∨ b%3=1 ∨ b%3=2 by omega) with y0|y0|y0 <;> omega
  · have H := hab.mpr hd
    have H' := hac.mpr hd
    have H'' := hbc.mpr hd
    omega

private theorem eq3B (bad : Bad P n) (h : Ad P n a b c d)
    (ha : a%5=r) (hb : b%5=r) (hc : c%5=r) (hd : d%5=0) :
    3 ∣ a-b ∧ 3 ∣ a-c ∧ 3 ∣ d := by
  apply eq3_of_B
  · apply excl
    · rintro ⟨k,hk⟩
      exact (h.sw'.rot hk).sw'.hit bad (by omega)
    · rintro ⟨k,hk⟩
      exact (h.nd.sw'.rot (show a+b+ -d=3*k by omega)).sw'.hit bad (by omega)
  · apply excl
    · rintro ⟨k,hk⟩
      exact (h.ex.rot (show c+d+a=3*k by omega)).sw'.hit bad (by omega)
    · rintro ⟨k,hk⟩
      exact (h.nd.ex.rot (show c+ -d+a=3*k by omega)).sw'.hit bad (by omega)
  · apply excl
    · rintro ⟨k,hk⟩
      exact (h.sw.ex.rot (show c+d+b=3*k by omega)).sw'.hit bad (by omega)
    · rintro ⟨k,hk⟩
      exact (h.nd.sw.ex.rot (show c+ -d+b=3*k by omega)).sw'.hit bad (by omega)
  · rintro ⟨k,hk⟩
    exact (h.nb.rot (show a+ -b+c=3*k by omega)).sw.sw'.hit bad (by omega)
  · rintro ⟨k,hk⟩
    exact (h.na.rot (show -a+b+c=3*k by omega)).sw'.hit bad (by omega)

theorem forcedB (bad : Bad P n) (h : Ad P n a b c d)
    (ha : a%5=r) (hb : b%5=r) (hc : c%5=r) (hd : d%5=0) :
    a=b ∧ a=c ∧ d=0 := by
  have E : Div3 P n r r := by
    intro x y z w hx h1 h2 h3 h4
    have H := eq3B bad hx.sw' h1 h2 h4 h3
    exact ⟨H.1,H.2.2⟩
  obtain ⟨he,h0⟩ := zero_slot E h.sw' ha hb hd hc
  refine ⟨he,?_,h0⟩
  have ht := eq3B bad h ha hb hc hd
  obtain ⟨k,hk⟩ : 3 ∣ d-c+a := by omega
  have H := zero_slot E (h.ex.sw.plus hk).ex (by omega) hb (by omega) (by omega)
  omega

end Erdos338.Binary.Five
