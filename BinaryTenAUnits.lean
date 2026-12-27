import BinaryTenACore

/-! Residue profiles Y₁,Y₂ have the equal first three entries r modulo five
and fourth entry r or 2r. The signed triples involving the fourth entry
give the necessary congruences modulo three. -/

namespace Erdos338.Binary.TenA
set_option autoImplicit false

variable {a b c d r : ℤ}

private theorem mixedY (h : Ad a b c d)
    (ha : a%5=r) (hb : b%5=r) (hc : c%5=r) (hd : d%5=r ∨ d%5=(2*r)%5) :
    3 ∣ a-b ↔ ¬3 ∣ d := by
  apply excl
  · rintro ⟨k,hk⟩
    exact (h.nb.turn (show a+ -b+d=3*k by omega)).bc.hit (by omega)
  · rintro ⟨k,hk⟩
    exact (h.nb.nd.turn (show a+ -b+ -d=3*k by omega)).sw.bc.hit (by omega)

theorem plusY (h : Ad a b c d)
    (ha : a%5=r) (hb : b%5=r) (hc : c%5=r) :
    (d%5=r → ¬3 ∣ a+b-d) ∧ (d%5=(2*r)%5 → ¬3 ∣ a+b+d) := by
  constructor
  · rintro hd' ⟨k,hk⟩
    exact (h.nd.turn (show a+b+ -d=3*k by omega)).bc.hit (by omega)
  · rintro hd' ⟨k,hk⟩
    exact (h.turn hk).hit (by omega)

private theorem yUnitAux (h1 : 3 ∣ a-b ↔ ¬3 ∣ d) (h2 : 3 ∣ a-c ↔ ¬3 ∣ d)
    (h3 : 3 ∣ b-c ↔ ¬3 ∣ d)
    (h4 : ¬3 ∣ a+b+d) (h5 : ¬3 ∣ a+c+d) (h6 : ¬3 ∣ b+c+d) : ¬3 ∣ d := by
  intro hd
  have E (x y : ℤ) (e : 3 ∣ x-y ↔ ¬3 ∣ d) (f : ¬3 ∣ x+y+d) :
      3 ∣ x ↔ ¬3 ∣ y :=
    excl _ _ (fun h => f (Int.dvd_add h hd)) (fun h => e.mp h hd)
  have := E _ _ h1 h4
  have := E _ _ h2 h5
  have := E _ _ h3 h6
  omega

theorem unitY (h : Ad a b c d)
    (ha : a%5=r) (hb : b%5=r) (hc : c%5=r) (hd : d%5=r ∨ d%5=(2*r)%5) :
    (¬3 ∣ d) ∧ 3 ∣ a-b ∧ 3 ∣ a-c := by
  have h1 := mixedY h ha hb hc hd
  have h2 := mixedY h.bc ha hc hb hd
  have h3 := mixedY h.sw.bc hb hc ha hd
  suffices hh : ¬3 ∣ d from ⟨hh,h1.mpr hh,h2.mpr hh⟩
  intro hv
  have e (x y z : ℤ) (hx : Ad x y z d) (h1 : x%5=r) (h2 : y%5=r) (h3 : z%5=r) :
      ¬3 ∣ x+y+d := by
    have H := plusY hx h1 h2 h3
    rcases hd with h4|h4
    · have hnot := H.1 h4
      exact fun he => hnot (by clear * - he hv; omega)
    · exact H.2 h4
  exact yUnitAux h1 h2 h3 (e _ _ _ h ha hb hc) (e _ _ _ h.bc ha hc hb)
    (e _ _ _ h.sw.bc hb hc ha) hv

end Erdos338.Binary.TenA
