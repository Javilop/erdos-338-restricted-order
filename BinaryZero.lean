import BinaryShift

/-! Lifting for shapes B and C. Reflecting in both signs of the zero slot
forces one more factor of three in that slot and in the paired difference. -/

namespace Erdos338.Binary.Five
set_option autoImplicit false

def Div3 (P : Prop) (n r t : ℤ) : Prop :=
  ∀ ⦃a b c d : ℤ⦄, Ad P n a b c d →
    a%5=r → b%5=r → c%5=0 → d%5=t → 3 ∣ a-b ∧ 3 ∣ c

variable {P : Prop} {n a b c d r t : ℤ}

private theorem slot {k : ℕ} (e : Div3 P n r t)
    (ih : ∀ ⦃a b c d : ℤ⦄, Ad P n a b c d →
      a%5=r → b%5=r → c%5=0 → d%5=t → (3:ℤ)^k ∣ c)
    (h : Ad P n a b c d) (ha : a%5=r) (hb : b%5=r) (hc : c%5=0) (hd : d%5=t) :
    (3:ℤ)^(k+1) ∣ a-b ∧ (3:ℤ)^(k+1) ∣ c := by
  obtain ⟨hu,hv⟩ := e h ha hb hc hd
  obtain ⟨u,eu⟩ := Int.dvd_add hu hv
  obtain ⟨v,ev⟩ := Int.dvd_sub hu hv
  have H := ih h ha hb hc hd
  clear hu hv
  have Hu := ih (h.plus eu) (by omega) (by omega) (by omega) hd
  have Hv := ih (h.minus ev) (by omega) (by omega) (by omega) hd
  have U := Int.dvd_sub H Hu
  have V := Int.dvd_sub Hv H
  rw [show c-(c-2*u)=2*u by ring] at U
  rw [show c+2*v-c=2*v by ring] at V
  have U' : (3:ℤ)^(k+1) ∣ a-b+c := by
    rw [eu, pow_succ']
    exact mul_dvd_mul_left _ (lift2 _ U)
  have V' : (3:ℤ)^(k+1) ∣ a-b-c := by
    rw [ev, pow_succ']
    exact mul_dvd_mul_left _ (lift2 _ V)
  have X := Int.dvd_add U' V'
  have Y := Int.dvd_sub U' V'
  rw [show a-b+c+(a-b-c)=2*(a-b) by ring] at X
  rw [show a-b+c-(a-b-c)=2*c by ring] at Y
  exact ⟨lift2 _ X,lift2 _ Y⟩

private theorem slot_all (e : Div3 P n r t) (k : ℕ) :
    ∀ ⦃a b c d : ℤ⦄, Ad P n a b c d →
    a%5=r → b%5=r → c%5=0 → d%5=t → (3:ℤ)^k ∣ a-b ∧ (3:ℤ)^k ∣ c := by
  induction k with
  | zero =>
    intro _ _ _ _ _ _ _ _ _
    simp
  | succ k ih =>
    intro a b c d h ha hb hc hd
    exact slot e (fun _ _ _ _ h ha hb hc hd => (ih h ha hb hc hd).2) h ha hb hc hd

theorem zero_slot (e : Div3 P n r t) (h : Ad P n a b c d)
    (ha : a%5=r) (hb : b%5=r) (hc : c%5=0) (hd : d%5=t) :
    a=b ∧ c=0 :=
  ⟨sub_eq_zero.mp (all_zero fun k => (slot_all e k h ha hb hc hd).1),
    all_zero fun k => (slot_all e k h ha hb hc hd).2⟩

end Erdos338.Binary.Five
