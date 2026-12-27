import BinaryShift

/-! Case A. All four entries are equal modulo 5. -/

namespace Erdos338.Binary.Five
set_option autoImplicit false

variable {P : Prop} {n a b c d r : ℤ}

private theorem res3 {x y z : ℤ}
    (hu : ¬3 ∣ x-y+z) (hv : ¬3 ∣ y-x+z) (hw : ¬3 ∣ x+y-z)
    (hne : x%3 ≠ y%3) : z%3=0 ∧ (x%3=0 ∨ y%3=0) := by
  rcases (show x%3=0 ∨ x%3=1 ∨ x%3=2 by omega) with x0|x0|x0 <;>
    rcases (show y%3=0 ∨ y%3=1 ∨ y%3=2 by omega) with y0|y0|y0 <;> omega

private theorem stopA (bad : Bad P n) (h : Ad P n a b c d)
    (ha : a%5=r) (hb : b%5=r) (hc : c%5=r) (hd : d%5=r) :
    (¬3 ∣ a-b+c) ∧ (¬3 ∣ a+b-c) := by
  constructor
  · rintro ⟨k, hk⟩
    exact (h.nb.rot (show a + -b + c = 3*k by omega)).sw'.hit bad (by omega)
  · rintro ⟨k, hk⟩
    exact (h.nc.rot (show a + b + -c = 3*k by omega)).sw'.hit bad (by omega)

private theorem eq3A (bad : Bad P n) (h : Ad P n a b c d)
    (ha : a%5=r) (hb : b%5=r) (hc : c%5=r) (hd : d%5=r) :
    a%3=c%3 := by
  by_contra hn
  obtain ⟨hb0, hz⟩ := res3 (x:=a) (y:=c) (z:=b)
    (by have := (stopA bad h ha hb hc hd).2; omega)
    (by have := (stopA bad h.sw hb ha hc hd).1; omega)
    (by have := (stopA bad h ha hb hc hd).1; omega) hn
  obtain ⟨hd0, _⟩ := res3 (x:=a) (y:=c) (z:=d)
    (by have := (stopA bad h.ex.sw hd hc ha hb).1; omega)
    (by have := (stopA bad h.ex hc hd ha hb).2; omega)
    (by have := (stopA bad h.ex hc hd ha hb).1; omega) hn
  rcases hz with hz | hz
  · have := (stopA bad h.sw' ha hb hd hc).1
    omega
  · have := (stopA bad h.ex.sw' hc hd hb ha).1
    omega


private def DA (P : Prop) (n r : ℤ) (k : ℕ) : Prop :=
  ∀ ⦃a b c d : ℤ⦄, Ad P n a b c d →
    a%5=r → b%5=r → c%5=r → d%5=r → (3:ℤ)^k ∣ a-c

private theorem slotA {k : ℕ} (bad : Bad P n) (ih : DA P n r k) (h : Ad P n a b c d)
    (ha : a%5=r) (hb : b%5=r) (hc : c%5=r) (hd : d%5=r) :
    (3:ℤ)^(k+1) ∣ a+b+c-3*d := by
  have hdv : 3 ∣ a+b+c := by
    have H := eq3A bad h ha hb hc hd
    have H' := eq3A bad h.sw hb ha hc hd
    clear * - H H'
    omega
  obtain ⟨v,hv⟩ := hdv
  have H := ih (h.rot hv).sw' (by omega) (by omega) hd (by omega)
  have H' := ih h.sw' ha hb hd hc
  have h2 := Int.dvd_add H H'
  rw [show 2*v-a-d+(a-d)=2*(v-d) by ring] at h2
  rw [hv, show 3*v-3*d=3*(v-d) by ring, pow_succ']
  exact mul_dvd_mul_left _ (lift2 _ h2)

private theorem allA (bad : Bad P n) (r : ℤ) (k : ℕ) : DA P n r k := by
  induction k with
  | zero =>
    intro _ _ _ _ _ _ _ _ _
    simp
  | succ k ih =>
    intro a b c d h ha hb hc hd
    have H := slotA bad ih h.sw' ha hb hd hc
    have H' := slotA bad ih h.ex.sw' hc hd hb ha
    have h4 := Int.dvd_sub H H'
    rw [show a+b+d-3*c-(c+d+b-3*a)=2*(2*(a-c)) by ring] at h4
    exact lift2 _ (lift2 _ h4)

theorem impossibleA (bad : Bad P n) (h : Ad P n a b c d)
    (ha : a%5=r) (hb : b%5=r) (hc : c%5=r) (hd : d%5=r) : False := by
  have ac := sub_eq_zero.mp (all_zero fun k => allA bad r k h ha hb hc hd)
  have bc := sub_eq_zero.mp (all_zero fun k => allA bad r k h.sw hb ha hc hd)
  have ad := sub_eq_zero.mp (all_zero fun k => allA bad r k h.sw' ha hb hd hc)
  subst c b d
  have h' : Ad P n (2*a) 0 0 0 := by
    refine ⟨?_, fun hp => ?_⟩
    · rw [← h.1]
      ring
    · have := h.2 hp
      unfold Mixed at this
      omega
  exact h'.sw.hit bad (by omega)

end Erdos338.Binary.Five
