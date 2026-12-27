import BinaryTenATail

/-! The resulting rational lines. Keeping the common divisor as a witness
makes the statement stable under all signed permutations of the majority
coordinates. In particular no reflection needs to preserve primitivity. -/

namespace Erdos338.Binary.TenA
set_option autoImplicit false

variable {a b c d r : ℤ}

def Small (a b c d : ℤ) : Prop :=
  ∃ t : ℤ, t ∣ a ∧ t ∣ b ∧ t ∣ c ∧ t ∣ d ∧ a^2+b^2+c^2+d^2 ≤ 43*t^2

private theorem yUnit (h : Ad a a a d) (ha : a%5=r) (hd : Tail d r) (hz : ¬3 ∣ a) :
    d=0 ∨ d=a ∨ d=2*a := by
  rcases hd with hd|hd
  · have hh : 3 ∣ d := by
      by_contra he
      exact hz ((zeroY h ha ha ha hd).2.2 he)
    obtain ⟨k,hk⟩ := hh
    have H := (h.nb.turn (show a+ -a+d=3*k by omega)).nb
    have E := exactY H.bc (by omega) ha (by omega)
    exact .inl (by omega)
  · have hu := unitTurn h ha ha ha hd hz
    rcases hd with hd|hd
    · obtain ⟨u,eu⟩ := hu.1 hd
      obtain ⟨H,h1,h2,_⟩ := turnY1 h ha ha hd eu
      have E := exactY H h1 ha h2
      exact .inr (.inl (by omega))
    · obtain ⟨u,eu⟩ := hu.2 hd
      obtain ⟨H,h1,h2,_⟩ := turnY2 h ha ha hd eu
      have E := exactY H h1 ha h2
      exact .inr (.inr (by omega))

theorem smallY (h : Ad a b c d) (ha : a%5=r) (hb : b%5=r) (hc : c%5=r)
    (hd : Tail d r) : Small a b c d := by
  have he := exactY h ha hb hc
  have hf := exactY h.bc ha hc hb
  subst b c
  by_cases hz : 3 ∣ a
  · obtain ⟨t,ht,hu⟩ := yZero h hz
    subst a
    refine ⟨t,dvd_mul_left _ _,dvd_mul_left _ _,dvd_mul_left _ _,?_,?_⟩
    · rcases hu with rfl|rfl|rfl|rfl|rfl <;> first | exact dvd_zero _ | exact dvd_mul_left _ _
    · rcases hu with rfl|rfl|rfl|rfl|rfl <;> nlinarith [sq_nonneg t]
  · have hu := yUnit h ha hd hz
    refine ⟨a,dvd_refl _,dvd_refl _,dvd_refl _,?_,?_⟩
    · rcases hu with rfl|rfl|rfl
      · exact dvd_zero _
      · exact dvd_refl _
      · exact dvd_mul_left _ _
    · rcases hu with rfl|rfl|rfl <;> nlinarith

theorem smallX (h : Ad a b c d) (ha : a%5=r) (hb : b%5=r) (hc : c%5=0)
    (hd : Tail d r) : Small a b c d := by
  have he := anyX h ha hb hc
  subst b
  have hz := anyNonzeroC h ha hc
  rcases hd with hd|hd|hd
  · obtain ⟨t,ht,h0,hu⟩ := reach0 h ha hc hd
    subst a d
    refine ⟨t,dvd_mul_left _ _,dvd_mul_left _ _,?_,dvd_zero _,?_⟩
    · rcases hu with rfl|rfl <;> exact dvd_mul_left _ _
    · rcases hu with rfl|rfl <;> nlinarith [sq_nonneg t]
  · obtain ⟨h0,hu⟩ := reach1 h ha hc hd hz
    subst d
    refine ⟨a,dvd_refl _,dvd_refl _,?_,dvd_mul_left _ _,?_⟩
    · rcases hu with rfl|rfl <;> exact dvd_mul_left _ _
    · rcases hu with rfl|rfl <;> nlinarith [sq_nonneg a]
  · obtain ⟨h0,hu⟩ := reach2 h ha hc hd hz
    subst d
    refine ⟨a,dvd_refl _,dvd_refl _,?_,dvd_mul_left _ _,?_⟩
    · rcases hu with rfl|rfl <;> exact dvd_mul_left _ _
    · rcases hu with rfl|rfl <;> nlinarith [sq_nonneg a]

end Erdos338.Binary.TenA
