import BinaryTenALift

/-! The X profiles lift simultaneously. The two possible nonzero fourth
residues lead to the factors four and five, both units at three. -/

namespace Erdos338.Binary.TenA
set_option autoImplicit false

variable {a b c d r : ℤ}

private theorem unitStep {k : ℕ} (ih : DX k) (h : Ad a b c d)
    (ha : a%5=r) (hb : b%5=r) (hc : c%5=0) (hd : d%5=r ∨ d%5=(2*r)%5)
    (he : 3 ∣ a-b) (hv : 3 ∣ a-c-d) :
    (3:ℤ)^(k+1) ∣ a-b := by
  obtain ⟨u,hu⟩ := hv
  obtain ⟨v,hv⟩ : 3 ∣ b-c-d := by clear * - he hu; omega
  rcases hd with hd|hd
  · obtain ⟨h1,ha1,hc1,hd1⟩ := mix1 h ha hc hd hu
    obtain ⟨h2,hb2,hc2,hd2⟩ := mix1 h.sw hb hc hd hv
    have H := Int.dvd_sub (ih h1 ha1 hb hc1 (.inr (.inl hd1)))
      (ih h2 hb2 ha hc2 (.inr (.inl hd2)))
    have HH := mul_dvd_mul_left (3:ℤ) H
    rw [← pow_succ',show 3*(a-2*u-b-(b-2*v-a))=4*(a-b) by omega] at HH
    exact cancel (by decide) HH
  · obtain ⟨h1,ha1,hc1,hd1⟩ := mix2 h ha hc hd hu
    obtain ⟨h2,hb2,hc2,hd2⟩ := mix2 h.sw hb hc hd hv
    have H := Int.dvd_sub (ih h1 ha1 hb hc1 (.inr (.inr hd1)))
      (ih h2 hb2 ha hc2 (.inr (.inr hd2)))
    have HH := mul_dvd_mul_left (3:ℤ) H
    rw [← pow_succ',show 3*(c+2*u-b-(c+2*v-a))=5*(a-b) by omega] at HH
    exact cancel (by decide) HH

theorem orientX (h : Ad a b c d) (ha : a%5=r) (hb : b%5=r) (hc : c%5=0)
    (hd : d%5=r ∨ d%5=(2*r)%5) (hz : ¬3 ∣ c) :
    (3 ∣ a-c-d ∨ 3 ∣ a- -c-d) ∧ ¬3 ∣ a := by
  obtain ⟨hu,_,H⟩ := unitX h ha hb hc hd
  have H' := H.mpr hz
  clear * - hu H' hz
  rcases (show c%3=1 ∨ c%3=2 by omega) with e|e <;>
    rcases (show d%3=1 ∨ d%3=2 by omega) with f|f <;> omega

theorem liftX (k : ℕ) : DX k := by
  induction k with
  | zero =>
    intro _ _ _ _ _ _ _ _ _ _
    simp
  | succ k ih =>
    intro a b c d r h ha hb hc hd
    have he : 3 ∣ a-b := by
      rcases hd with hd|hd
      · exact (zeroX h ha hb hc hd).1
      · exact (unitX h ha hb hc hd).2.1
    by_cases hz : 3 ∣ c
    · apply both (slotC ih h ha hb hc hd he hz)
      rw [sub_eq_add_neg (a-b)]
      exact slotC ih h.nc ha hb (by omega) hd he (Int.dvd_neg.mpr hz)
    rcases hd with hd|hd
    · have h0 := (zeroX h ha hb hc hd).2.1.resolve_left hz
      apply both (slotD ih h ha hb hc hd he h0)
      rw [sub_eq_add_neg (a-b)]
      exact slotD ih h.nd ha hb hc (by omega) he (Int.dvd_neg.mpr h0)
    · rcases (orientX h ha hb hc hd hz).1 with hdv|hdv
      · exact unitStep ih h ha hb hc hd he hdv
      · exact unitStep ih h.nc ha hb (by omega) hd he hdv

theorem exactX (h : Ad a b c d) (ha : a%5=r) (hb : b%5=r) (hc : c%5=0)
    (hd : Tail d r) : a=b :=
  sub_eq_zero.mp (all_zero fun k => liftX k h ha hb hc hd)

theorem exactXC (h : Ad a b c d) (ha : a%5=r) (hb : b%5=r) (hc : c%5=0)
    (hd : Tail d r) (hz : 3 ∣ c) : c=0 := by
  have he := exactX h ha hb hc hd
  have E := all_zero (x:=a-b+c) fun k => by
    cases k with
    | zero => simp
    | succ k => exact slotC (liftX k) h ha hb hc hd (by omega) hz
  omega

theorem exactXD (h : Ad a b c d) (ha : a%5=r) (hb : b%5=r) (hc : c%5=0)
    (hd : d%5=0) (hz : 3 ∣ d) : d=0 := by
  have he := exactX h ha hb hc (.inl hd)
  have E := all_zero (x:=a-b+d) fun k => by
    cases k with
    | zero => simp
    | succ k => exact slotD (liftX k) h ha hb hc hd (by omega) hz
  omega

end Erdos338.Binary.TenA
