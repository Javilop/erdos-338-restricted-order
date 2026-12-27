import BinaryB

/-! Cases C and D. One whole block vanishes modulo 5. -/

namespace Erdos338.Binary.Five
set_option autoImplicit false

variable {P : Prop} {n a b c d r : ℤ}

/-- Any integral signed reflection involving both entries in the zero block
and one other entry would give an immediate cross pair. -/
private theorem tails (bad : Bad P n) (h : Ad P n a b c d)
    (hc : c%5=0) (hd : d%5=0) :
    (3 ∣ c+d ↔ ¬3 ∣ a) ∧ (3 ∣ c-d ↔ ¬3 ∣ a) := by
  constructor
  · apply excl
    · rintro ⟨k,hk⟩
      exact (h.ex.rot hk).ex.hit bad (by omega)
    · rintro ⟨k,hk⟩
      exact (h.na.ex.rot (show c+d+ -a=3*k by omega)).ex.hit bad (by omega)
  · apply excl
    · rintro ⟨k,hk⟩
      exact (h.nd.ex.rot (show c+ -d+a=3*k by omega)).ex.hit bad (by omega)
    · rintro ⟨k,hk⟩
      exact (h.nd.na.ex.rot (show c+ -d+ -a=3*k by omega)).ex.hit bad (by omega)

/-- A positive first pair may be excluded by direct escape (D) or by
transfer to B, whose exact diagonal contradicts Mixed (C). -/
private theorem reduce3 {a b c d : ℤ}
    (h1 : (3 ∣ c+d ↔ ¬3 ∣ a) ∧ (3 ∣ c-d ↔ ¬3 ∣ a))
    (h2 : (3 ∣ c+d ↔ ¬3 ∣ b) ∧ (3 ∣ c-d ↔ ¬3 ∣ b))
    (hc : 3 ∣ a+b ↔ ¬3 ∣ c) (hd : 3 ∣ a+b ↔ ¬3 ∣ d) :
    3 ∣ a-b ∧ 3 ∣ c := by
  by_cases ha : 3 ∣ a
  · have hb : 3 ∣ b := by by_contra hn; exact h1.1.mp (h2.1.mpr hn) ha
    have hc' := hc.mp (Int.dvd_add ha hb)
    have hd' := hd.mp (Int.dvd_add ha hb)
    exact (hc' ((excl c d (mt h1.1.mp (not_not.mpr ha))
      (mt h1.2.mp (not_not.mpr ha))).mpr hd')).elim
  · have hs := h1.1.mpr ha
    have ht := h1.2.mpr ha
    have hc' : 3 ∣ c := by clear * - hs ht; omega
    have hb : ¬3 ∣ b := h2.1.mp hs
    have hne := mt hc.mp (not_not.mpr hc')
    refine ⟨?_,hc'⟩
    by_contra hn
    exact ha ((excl a b hne hn).mpr hb)


private theorem noB (bad : Bad True n) (h : Ad True n a b c d)
    (ha : a%5=r) (hb : b%5=r) (hc : c%5=r) (hd : d%5=0) : False := by
  have he := (forcedB bad h ha hb hc hd).2.1
  have hm := h.2 trivial
  unfold Mixed at hm
  omega

private theorem toB (bad : Bad True n) (h : Ad True n a b c d)
    (ha : a%5=r) (hb : b%5=r) (hc : c%5=0) (hd : d%5=0) :
    ¬3 ∣ a+b+c := by
  rintro ⟨k,hk⟩
  exact noB bad (h.rot hk).nc rfl (by omega) (by omega) hd

private theorem sourceC (bad : Bad True n) (h : Ad True n a b c d)
    (ha : a%5=r) (hb : b%5=r) (hc : c%5=0) (hd : d%5=0) :
    3 ∣ a+b ↔ ¬3 ∣ c := by
  apply excl _ _ (toB bad h ha hb hc hd)
  rw [sub_eq_add_neg]
  exact toB bad h.nc ha hb (by omega) hd

theorem forcedC (bad : Bad True n) (h : Ad True n a b c d)
    (ha : a%5=r) (hb : b%5=r) (hc : c%5=0) (hd : d%5=0) :
    a=b ∧ c=0 ∧ d=0 := by
  have E : Div3 True n r 0 := by
    intro x y z w hx h1 h2 h3 h4
    exact reduce3 (tails bad hx h3 h4) (tails bad hx.sw h3 h4)
      (sourceC bad hx h1 h2 h3 h4) (sourceC bad hx.sw' h1 h2 h4 h3)
  obtain ⟨he,h0⟩ := zero_slot E h ha hb hc hd
  exact ⟨he,h0,(zero_slot E h.sw' ha hb hd hc).2⟩

private theorem positiveD (bad : Bad P n) (h : Ad P n a b c d)
    (ha : a%5=r) (hb : b%5=(2*r)%5) (hc : c%5=0) (hd : d%5=0) :
    ¬3 ∣ a+b+c := by
  rintro ⟨k,hk⟩
  exact (h.rot hk).sw.sw'.hit bad (by omega)

private theorem sourceD (bad : Bad P n) (h : Ad P n a b c d)
    (ha : a%5=r) (hb : b%5=(2*r)%5) (hc : c%5=0) (hd : d%5=0) :
    3 ∣ a+b ↔ ¬3 ∣ c := by
  apply excl _ _ (positiveD bad h ha hb hc hd)
  rw [sub_eq_add_neg]
  exact positiveD bad h.nc ha hb (by omega) hd

theorem impossibleD (bad : Bad P n) (h : Ad P n a b c d)
    (ha : a%5=r) (hb : b%5=(2*r)%5) (hc : c%5=0) (hd : d%5=0) : False := by
  have H := reduce3 (tails bad h hc hd) (tails bad h.sw hc hd)
    (sourceD bad h ha hb hc hd) (sourceD bad h.sw' ha hb hd hc)
  obtain ⟨k,hk⟩ := Int.dvd_add H.1 H.2
  exact (h.nb.rot (show a+ -b+c=3*k by omega)).sw'.hit bad (by omega)

end Erdos338.Binary.Five
