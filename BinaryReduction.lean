import BinaryForm

/-! Reduction of positive primitive integral binary forms by minimizing
the leading coefficient among representatives of a given set of values. -/

namespace Erdos338.Binary
set_option autoImplicit false

private def Representative (S : Set ℕ) (a b c : ℤ) : Prop :=
  Positive a b c ∧ Primitive a b c ∧ S = values a b c

variable {S : Set ℕ} {a b c : ℤ}

private theorem shear (h : Representative S a b c) (t : ℤ) :
    Representative S a (b + 2*a*t) (c + (a*t^2 + b*t)) := by
  refine ⟨⟨h.1.1, ?_⟩, ?_, h.2.2.trans ?_⟩
  · linarith only [h.1.2]
  · intro d hd ha hb hc
    have hb' : d ∣ b := by
      have hh := Int.dvd_sub hb
        (show d ∣ 2*a*t from Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_right ha))
      rwa [add_sub_cancel_right] at hh
    have hc' : d ∣ c := by
      have hh := Int.dvd_sub hc (show d ∣ a*t^2 + b*t from
        Int.dvd_add (Int.dvd_mul_of_dvd_left ha) (Int.dvd_mul_of_dvd_left hb'))
      rwa [add_sub_cancel_right] at hh
    exact h.2.1 d hd ha hb' hc'
  · apply Set.ext
    intro n
    constructor
    · rintro ⟨hn, x, y, hxy⟩
      refine ⟨hn, x - t*y, y, ?_⟩
      rw [← hxy]
      unfold value
      ring
    · rintro ⟨hn, x, y, hxy⟩
      refine ⟨hn, x + t*y, y, ?_⟩
      rw [← hxy]
      unfold value
      ring

private theorem reflectX (h : Representative S a b c) :
    Representative S a (-b) c := by
  refine ⟨⟨h.1.1, ?_⟩, ?_, h.2.2.trans ?_⟩
  · linarith only [h.1.2]
  · intro d hd ha hb hc
    exact h.2.1 d hd ha (Int.dvd_neg.mp hb) hc
  · apply Set.ext
    intro n
    constructor <;> rintro ⟨hn, x, y, hxy⟩ <;> refine ⟨hn, -x, y, ?_⟩ <;>
      rw [← hxy] <;> unfold value <;> ring

private theorem interchange (h : Representative S a b c) :
    Representative S c b a := by
  refine ⟨⟨?_, ?_⟩, ?_, h.2.2.trans ?_⟩
  · by_contra hc
    have hmul := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ 4*a by linarith only [h.1.1]) (le_of_not_gt hc)
    linarith only [hmul, h.1.2, sq_nonneg b]
  · linarith only [h.1.2]
  · intro d hd hc hb ha
    exact h.2.1 d hd ha hb hc
  · apply Set.ext
    intro n
    constructor <;> rintro ⟨hn, x, y, hxy⟩ <;> refine ⟨hn, y, x, ?_⟩ <;>
      rw [← hxy] <;> unfold value <;> ring

/-- Center the middle coefficient modulo 2a and choose its nonnegative sign. -/
private theorem centered (h : Representative S a b c) :
    ∃ B C, Representative S a B C ∧ 0 ≤ B ∧ B ≤ a := by
  have ha : 0 < 2*a := by linarith only [h.1.1]
  let t := -((b+a)/(2*a))
  have he : b + 2*a*t = (b+a) % (2*a) - a := by
    rw [Int.emod_def]
    unfold t
    ring
  have hl := Int.emod_nonneg (b+a) ha.ne'
  have hu := Int.emod_lt_of_pos (b+a) ha
  have hs := shear h t
  by_cases hb : 0 ≤ b + 2*a*t
  · exact ⟨_, _, hs, hb, by omega⟩
  · exact ⟨_, _, reflectX hs, by omega, by omega⟩

/-- Every positive primitive binary form has the same positive values as
a primitive reduced form. The third coefficient cannot fall below the
minimum first coefficient, since the variables can be interchanged. -/
theorem reduction {a b c : ℤ} (pos : Positive a b c) (prim : Primitive a b c) :
    ∃ A B C : ℤ, Reduced A B C ∧ Primitive A B C ∧ values a b c = values A B C := by
  classical
  let P (n : ℕ) := ∃ u v, Representative (values a b c) n u v
  have hex : ∃ n, P n := by
    refine ⟨a.toNat, b, c, ?_⟩
    rw [Int.toNat_of_nonneg pos.1.le]
    exact ⟨pos, prim, rfl⟩
  obtain ⟨u, v, huv⟩ : ∃ u v, Representative (values a b c) (Nat.find hex) u v :=
    Nat.find_spec hex
  obtain ⟨B, C, h, hB, hBA⟩ := centered huv
  have h' := interchange h
  have hC : P C.toNat := by
    refine ⟨B, (Nat.find hex : ℤ), ?_⟩
    rwa [Int.toNat_of_nonneg h'.1.1.le]
  have hmin := Int.ofNat_le.mpr (Nat.find_min' hex hC)
  rw [Int.toNat_of_nonneg h'.1.1.le] at hmin
  exact ⟨_, _, _, ⟨h.1.1, hB, hBA, hmin⟩, h.2⟩

end Erdos338.Binary
