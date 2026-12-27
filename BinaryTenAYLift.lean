import BinaryTenAExactX

/-! Lifting the equality of the three like entries. A multiple of three
in the majority block gives a direct transition into X. Otherwise two
reflections involving the minority coordinate control the next digit. -/

namespace Erdos338.Binary.TenA
set_option autoImplicit false

variable {a b c d r : ℤ}

theorem normalizeTail (h : Ad a b c d) (ha : a%5=r) (hb : b%5=r) :
    Tail d r ∨ Tail (-d) r := by
  have hn : r ≠ 0 := by
    intro he
    exact h.hit (by omega)
  unfold Tail
  rcases (show r=1 ∨ r=2 ∨ r=3 ∨ r=4 by omega) with H|H|H|H <;> omega

theorem anyX (h : Ad a b c d) (ha : a%5=r) (hb : b%5=r) (hc : c%5=0) :
    a=b := by
  rcases normalizeTail h ha hb with H|H
  · exact exactX h ha hb hc H
  · exact exactX h.nd ha hb hc H

theorem toX (h : Ad a b c d) (ha : a%5=r) (hb : b%5=r) (hc : c%5=r)
    (hz : 3 ∣ a+b-c) : a=b := by
  obtain ⟨k,hk⟩ := hz
  have H := anyX (h.nc.rot (show a+b+ -c=3*k by omega)) rfl (by omega) (by omega)
  omega

def DY (k : ℕ) :=
  ∀ ⦃a b c d r : ℤ⦄, Ad a b c d → a%5=r → b%5=r → c%5=r → Tail d r →
    (3:ℤ)^k ∣ a-b

theorem slotY {k : ℕ} (ih : DY k) (h : Ad a b c d) (ha : a%5=r)
    (hb : b%5=r) (hc : c%5=r) (hd : d%5=0) (he : 3 ∣ a-b) (hz : 3 ∣ d) :
    (3:ℤ)^(k+1) ∣ a-b+d := by
  obtain ⟨u,hu⟩ := Int.dvd_add he hz
  have H := (h.nb.turn (show a+ -b+d=3*u by omega)).nb
  exact gain hu (ih h ha hb hc (.inl hd))
    (ih H (by omega) (by omega) hc (.inl (by omega)))

theorem turnY1 (h : Ad a b c d) (ha : a%5=r) (hb : b%5=r) (hd : d%5=r)
    {u : ℤ} (hu : a+b+d=3*u) :
    Ad (-(a-2*u)) c (-(b-2*u)) (-(d-2*u)) ∧ (-(a-2*u))%5=r ∧
    (-(b-2*u))%5=r ∧ (-(d-2*u))%5=r :=
  ⟨(h.turn hu).na.nb.nd.bc,by omega,by omega,by omega⟩

theorem turnY2 (h : Ad a b c d) (ha : a%5=r) (hb : b%5=r) (hd : d%5=(2*r)%5)
    {u : ℤ} (hu : a+b-d=3*u) :
    Ad (a-2*u) c (b-2*u) (-(-d-2*u)) ∧ (a-2*u)%5=r ∧
    (b-2*u)%5=r ∧ (-(-d-2*u))%5=(2*r)%5 :=
  ⟨(h.nd.turn (show a+b+ -d=3*u by omega)).nd.bc,by omega,by omega,by omega⟩

theorem unitTurn (h : Ad a b c d) (ha : a%5=r) (hb : b%5=r) (hc : c%5=r)
    (hd : d%5=r ∨ d%5=(2*r)%5) (hz : ¬3 ∣ a) :
    (d%5=r → 3 ∣ a+b+d) ∧ (d%5=(2*r)%5 → 3 ∣ a+b-d) := by
  have H := plusY h ha hb hc
  obtain ⟨hu,he,_⟩ := unitY h ha hb hc hd
  have hn : ¬3 ∣ a+b := by clear * - hz he; omega
  constructor
  · intro ht
    by_contra hv
    exact hn ((excl _ _ hv (H.1 ht)).mpr hu)
  · intro ht
    by_contra hv
    exact hn ((excl _ _ (H.2 ht) hv).mpr hu)

private theorem yStep {k : ℕ} (ih : DY k) (h : Ad a b c d)
    (ha : a%5=r) (hb : b%5=r) (hc : c%5=r) (hd : d%5=r ∨ d%5=(2*r)%5)
    (hz : ¬3 ∣ c) : (3:ℤ)^(k+1) ∣ a-b := by
  have hu := unitTurn h.sw.ac hc ha hb hd hz
  have hv := unitTurn h.ac hc hb ha hd hz
  rcases hd with hd|hd
  · obtain ⟨u,eu⟩ := hu.1 hd
    obtain ⟨v,ev⟩ := hv.1 hd
    obtain ⟨h1,hc1,ha1,hd1⟩ := turnY1 h.sw.ac hc ha hd eu
    obtain ⟨h2,hc2,hb2,hd2⟩ := turnY1 h.ac hc hb hd ev
    have H := Int.dvd_sub (ih h1 hc1 hb ha1 (.inr (.inl hd1)))
      (ih h2 hc2 ha hb2 (.inr (.inl hd2)))
    have HH := mul_dvd_mul_left (3:ℤ) H
    rw [← pow_succ',show 3*(-(c-2*u)-b-(-(c-2*v)-a))=5*(a-b) by omega] at HH
    exact cancel (by decide) HH
  · obtain ⟨u,eu⟩ := hu.2 hd
    obtain ⟨v,ev⟩ := hv.2 hd
    obtain ⟨h1,hc1,ha1,hd1⟩ := turnY2 h.sw.ac hc ha hd eu
    obtain ⟨h2,hc2,hb2,hd2⟩ := turnY2 h.ac hc hb hd ev
    have H := Int.dvd_sub (ih h1 hc1 hb ha1 (.inr (.inr hd1)))
      (ih h2 hc2 ha hb2 (.inr (.inr hd2)))
    have HH := mul_dvd_mul_left (3:ℤ) H
    rw [← pow_succ',show 3*(c-2*u-b-(c-2*v-a))=a-b by omega] at HH
    exact HH


theorem liftY (k : ℕ) : DY k := by
  induction k with
  | zero =>
    intro _ _ _ _ _ _ _ _ _ _
    simp
  | succ k ih =>
    intro a b c d r h ha hb hc hd
    rcases hd with hd|hd
    · obtain ⟨he,hf,hg⟩ := zeroY h ha hb hc hd
      by_cases hz : 3 ∣ d
      · apply both (slotY ih h ha hb hc hd he hz)
        rw [sub_eq_add_neg (a-b)]
        exact slotY ih h.nd ha hb hc (by omega) he (Int.dvd_neg.mpr hz)
      · have hv := hg hz
        rw [toX h ha hb hc (by clear * - he hf hv; omega), sub_self]
        exact dvd_zero _
    · by_cases hz : 3 ∣ c
      · obtain ⟨_,he,hf⟩ := unitY h ha hb hc hd
        rw [toX h ha hb hc (by clear * - he hf hz; omega), sub_self]
        exact dvd_zero _
      · exact yStep ih h ha hb hc hd hz

theorem exactY (h : Ad a b c d) (ha : a%5=r) (hb : b%5=r) (hc : c%5=r) :
    a=b := by
  rcases normalizeTail h ha hb with H|H
  · exact sub_eq_zero.mp (all_zero fun k => liftY k h ha hb hc H)
  · exact sub_eq_zero.mp (all_zero fun k => liftY k h.nd ha hb hc H)

end Erdos338.Binary.TenA
