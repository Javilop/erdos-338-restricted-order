import BinaryTenAUnits

/-! Profiles X₁ and X₂ have shape (r,r,0,r) and (r,r,0,2r). An apparent
extra class with the fourth coordinate divisible by three is ruled out
by a transition to Y. -/

namespace Erdos338.Binary.TenA
set_option autoImplicit false

variable {a b c d r : ℤ}

theorem twiceNo (h : Ad a b c d)
    (ha : a%5=r) (hb : b%5=r) (hd : d%5=(2*r)%5) :
    ¬3 ∣ a+b+d := by
  rintro ⟨k,hk⟩
  exact (h.turn hk).hit (by omega)

private theorem sideX (h : Ad a b c d)
    (ha : a%5=r) (hb : b%5=r) (hc : c%5=0) (hd : d%5=r ∨ d%5=(2*r)%5) :
    3 ∣ a+d ↔ ¬3 ∣ c := by
  apply excl
  · rintro ⟨k,hk⟩
    have H := h.bc.turn (show a+c+d=3*k by omega)
    rcases hd with hd|hd
    · exact H.bc.hit (by omega)
    · exact H.sw.bc.hit (by omega)
  · rintro ⟨k,hk⟩
    have H := h.nc.bc.turn (show a+ -c+d=3*k by omega)
    rcases hd with hd|hd
    · exact H.bc.hit (by omega)
    · exact H.sw.bc.hit (by omega)

private theorem mixedX (h : Ad a b c d)
    (ha : a%5=r) (hb : b%5=r) (hc : c%5=0) (hd : d%5=r ∨ d%5=(2*r)%5) :
    3 ∣ a-b ↔ ¬3 ∣ d := by
  apply excl
  · rintro ⟨k,hk⟩
    have H := h.nb.turn (show a+ -b+d=3*k by omega)
    rcases hd with hd|hd
    · exact H.sw.bc.hit (by omega)
    · exact H.hit (by omega)
  · rintro ⟨k,hk⟩
    have H := h.nb.nd.turn (show a+ -b+ -d=3*k by omega)
    rcases hd with hd|hd
    · exact H.bc.hit (by omega)
    · exact H.hit (by omega)

private theorem toY (h : Ad a b c d)
    (ha : a%5=r) (hb : b%5=r) (hc : c%5=0) (hd : d%5=r ∨ d%5=(2*r)%5) :
    3 ∣ a+b+c → ¬3 ∣ d := by
  rintro ⟨k,hk⟩
  have H := (h.rot hk).nc
  rcases hd with hd|hd
  · exact (unitY H rfl (by omega) (by omega) (.inr (by omega))).1
  · have HH := (unitY H.nd rfl (by omega) (by omega) (.inl (by omega))).1
    exact fun h => HH (Int.dvd_neg.mpr h)

private theorem oppX (h1 : 3 ∣ a+d ↔ ¬3 ∣ c) (h2 : 3 ∣ b+d ↔ ¬3 ∣ c)
    (h3 : 3 ∣ a-b ↔ ¬3 ∣ d) (hd : 3 ∣ d) : 3 ∣ a+b+c := by
  have hn := mt h3.mp (not_not.mpr hd)
  have hc : 3 ∣ c := by
    by_contra he
    have h := Int.dvd_sub (h1.mpr he) (h2.mpr he)
    exact hn (by simpa using h)
  have hb : ¬3 ∣ b := fun he => h2.mp (Int.dvd_add he hd) hc
  have ha : ¬3 ∣ a := fun he => h1.mp (Int.dvd_add he hd) hc
  apply Int.dvd_add _ hc
  by_contra he
  exact ha ((excl _ _ he hn).mpr hb)

theorem unitX (h : Ad a b c d)
    (ha : a%5=r) (hb : b%5=r) (hc : c%5=0) (hd : d%5=r ∨ d%5=(2*r)%5) :
    (¬3 ∣ d) ∧ 3 ∣ a-b ∧ (3 ∣ a+d ↔ ¬3 ∣ c) := by
  have h1 := sideX h ha hb hc hd
  have h2 := sideX h.sw hb ha hc hd
  have h3 := mixedX h ha hb hc hd
  have hu : ¬3 ∣ d := fun hv => toY h ha hb hc hd (oppX h1 h2 h3 hv) hv
  exact ⟨hu,h3.mpr hu,h1⟩

end Erdos338.Binary.TenA
