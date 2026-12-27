import BinaryTenAXUnits

/-! Finishing the profiles with a zero residue in the majority block.
The third coordinate cannot vanish modulo three. If the minority entry
also vanishes modulo five, reflection transfers the vector to X₁. -/

namespace Erdos338.Binary.TenA
set_option autoImplicit false

variable {a b c d r : ℤ}

private theorem noThree (h : Ad a a 0 d) : ¬3 ∣ a := by
  rintro ⟨k,hk⟩
  have H := (h.rot (show a+a+0=3*(2*k) by omega)).nc
  have E := exactY H.bc rfl (by omega) rfl
  exact h.hit (by omega)

private theorem nonzeroC (h : Ad a a c d) (ha : a%5=r) (hc : c%5=0)
    (hd : Tail d r) : ¬3 ∣ c := by
  intro hz
  have h0 := exactXC h ha ha hc hd hz
  subst c
  have H := noThree h
  have P := h.par
  rcases hd with hd|hd
  · have hh : 3 ∣ d := by
      by_contra he
      exact H ((zeroX h ha ha hc hd).2.2.2 he)
    have E := exactXD h ha ha hc hd hh
    omega
  · obtain ⟨hu,_,he⟩ := unitX h ha ha hc hd
    have hv : 3 ∣ a-0-d := by
      have hh := mt he.mp (not_not.mpr hz)
      by_contra hn
      simp only [sub_zero] at hn
      exact H ((excl _ _ hh hn).mpr hu)
    rcases hd with hd|hd
    · have E := line1 h ha hc hd hv
      omega
    · exact twiceNo h ha ha hd (by clear * - hv; omega)

theorem anyNonzeroC (h : Ad a a c d) (ha : a%5=r) (hc : c%5=0) :
    ¬3 ∣ c := by
  rcases normalizeTail h ha ha with H|H
  · exact nonzeroC h ha hc H
  · exact nonzeroC h.nd ha hc H

theorem reach0 (h : Ad a a c d) (ha : a%5=r) (hc : c%5=0)
    (hd : d%5=0) : ∃ t : ℤ, a=3*t ∧ d=0 ∧ (c=5*t ∨ c= -5*t) := by
  have hz := nonzeroC h ha hc (.inl hd)
  have he := zeroX h ha ha hc hd
  have h0 := exactXD h ha ha hc hd (he.2.1.resolve_left hz)
  obtain ⟨t,ht⟩ := he.2.2.1 hz
  have H := (h.turn (show a+a+d=3*(2*t) by omega)).nd
  have H' := reach1 H rfl hc (by omega) hz
  exact ⟨t,ht,h0,by omega⟩

/-- If the first three entries of Y coincide and are divisible by 3,
reflect their signed sum to give a new vector with entries t,t,−5t. -/
theorem yZero (h : Ad a a a d) (he : 3 ∣ a) :
    ∃ t : ℤ, a=3*t ∧ (d=0 ∨ d=2*t ∨ d= -2*t ∨ d=4*t ∨ d= -4*t) := by
  obtain ⟨t,ht⟩ := he
  have H := h.nc.rot (show a+a+ -a=3*t by omega)
  rw [show a-2*t=t by omega, show -a-2*t= -5*t by omega] at H
  have HC : (-5*t)%5=0 := by omega
  have hz := anyNonzeroC H rfl HC
  refine ⟨t,ht,?_⟩
  have aux {w : ℤ} (h' : Ad t t (-5*t) w) (hD : Tail w (t%5)) :
      w=0 ∨ w=2*t ∨ w= -4*t := by
    rcases hD with hD|hD|hD
    · obtain ⟨_,_,e,_⟩ := reach0 h' rfl HC hD
      exact .inl e
    · exact .inr (.inr (reach1 h' rfl HC hD hz).1)
    · exact .inr (.inl (reach2 h' rfl HC hD hz).1)
  rcases normalizeTail H rfl rfl with he|he
  · have hh := aux H he
    omega
  · have hh := aux H.nd he
    omega

end Erdos338.Binary.TenA
