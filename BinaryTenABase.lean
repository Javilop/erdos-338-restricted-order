import BinaryTenAXBase

/-! The two profiles with fourth coordinate divisible by five. First
deduce the equalities modulo three for X₀, then use them to prune Y₀. -/

namespace Erdos338.Binary.TenA
set_option autoImplicit false

variable {a b c d r : ℤ}

private theorem avoid0 (h : Ad a b c d)
    (ha : a%5=r) (hb : b%5=r) (hc : c%5=0) (hd : d%5=0) :
    3 ∣ a+c ↔ ¬3 ∣ d := by
  apply excl
  · rintro ⟨k,hk⟩
    exact (h.bc.turn hk).bc.hit (by omega)
  · rintro ⟨k,hk⟩
    exact (h.bc.nd.turn (show a+c+ -d=3*k by omega)).bc.hit (by omega)

private theorem side0 (h : Ad a b c d)
    (ha : a%5=r) (hb : b%5=r) (hc : c%5=0) (hd : d%5=0) :
    ((¬3 ∣ d) → 3 ∣ a ∧ 3 ∣ c) ∧ (3 ∣ d → (3 ∣ a ↔ ¬3 ∣ c)) := by
  have H := avoid0 h ha hb hc hd
  have H' := avoid0 h.nc ha hb (by omega) hd
  clear * - H H'
  constructor
  · intro hn
    have H1 := H.mpr hn
    have H2 := H'.mpr hn
    omega
  · intro hd
    exact excl _ _ (fun he => H.mp he hd) (fun he => H'.mp he hd)

theorem zeroX (h : Ad a b c d)
    (ha : a%5=r) (hb : b%5=r) (hc : c%5=0) (hd : d%5=0) :
    3 ∣ a-b ∧ (3 ∣ c ∨ 3 ∣ d) ∧ ((¬3 ∣ c) → 3 ∣ a) ∧ ((¬3 ∣ d) → 3 ∣ a) := by
  have H := side0 h ha hb hc hd
  have H' := side0 h.sw hb ha hc hd
  by_cases hu : 3 ∣ d
  · refine ⟨?_,.inr hu,(H.2 hu).mpr,fun he => (he hu).elim⟩
    by_cases hw : 3 ∣ c
    · have h1 := mt (H.2 hu).mp (not_not.mpr hw)
      have h2 := mt (H'.2 hu).mp (not_not.mpr hw)
      by_contra hn
      have hh : 3 ∣ a+b := by
        by_contra he
        exact h1 ((excl _ _ he hn).mpr h2)
      obtain ⟨k,hk⟩ := Int.dvd_add hh hu
      have he := (unitX (h.turn hk).nd rfl (by omega) hc (.inl (by omega))).2.1
      exact hn (by simpa using he)
    · exact Int.dvd_sub ((H.2 hu).mpr hw) ((H'.2 hu).mpr hw)
  · have hh := H.1 hu
    exact ⟨Int.dvd_sub hh.1 (H'.1 hu).1, .inl hh.2, fun _ => hh.1, fun _ => hh.1⟩

private theorem sideY0 (h : Ad a b c d)
    (ha : a%5=r) (hb : b%5=r) (hc : c%5=r) (hd : d%5=0) :
    3 ∣ a+b ↔ ¬3 ∣ d := by
  apply excl
  · rintro ⟨k,hk⟩
    exact (h.turn hk).bc.hit (by omega)
  · rintro ⟨k,hk⟩
    exact (h.nd.turn (show a+b+ -d=3*k by omega)).bc.hit (by omega)

private theorem sameY0 (h : Ad a b c d)
    (ha : a%5=r) (hb : b%5=r) (hc : c%5=r) (hd : d%5=0) (hu : 3 ∣ d) :
    ¬3 ∣ a-b+c := by
  rintro ⟨k,hk⟩
  have H := (zeroX (h.nb.rot (show a+ -b+c=3*k by omega)).bc rfl
    (by omega) (by omega) hd).1
  have hn := mt (sideY0 h.sw.bc hb hc ha hd).mp (not_not.mpr hu)
  exact hn (by clear * - H hk; omega)

theorem zeroY (h : Ad a b c d)
    (ha : a%5=r) (hb : b%5=r) (hc : c%5=r) (hd : d%5=0) :
    3 ∣ a-b ∧ 3 ∣ a-c ∧ (¬3 ∣ d → 3 ∣ a) := by
  have h1 := sideY0 h ha hb hc hd
  have h2 := sideY0 h.bc ha hc hb hd
  have h3 := sideY0 h.sw.bc hb hc ha hd
  by_cases hu : 3 ∣ d
  · have H1 := mt h1.mp (not_not.mpr hu)
    have H2 := mt h2.mp (not_not.mpr hu)
    have H3 := mt h3.mp (not_not.mpr hu)
    have HA := sameY0 h ha hb hc hd hu
    have HB := sameY0 h.sw hb ha hc hd hu
    have HC := sameY0 h.bc ha hc hb hd hu
    refine ⟨?_,?_,fun he => (he hu).elim⟩ <;> clear * - H1 H2 H3 HA HB HC <;>
      rcases (show a%3=0 ∨ a%3=1 ∨ a%3=2 by omega) with x0|x0|x0 <;>
      rcases (show b%3=0 ∨ b%3=1 ∨ b%3=2 by omega) with y0|y0|y0 <;> omega
  · have H1 := h1.mpr hu
    have H2 := h2.mpr hu
    have H3 := h3.mpr hu
    clear * - H1 H2 H3
    omega

end Erdos338.Binary.TenA
