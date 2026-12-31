import LensData

/-! Slot arithmetic and independent readings of the three omission columns. -/
set_option autoImplicit false
namespace Erdos338.Four.Lens
variable {P Q H : ℕ → Prop} {b i : ℕ}

theorem slot_mem (hb : slot P Q H b) : 3*b ∈ basis P Q H :=
  Or.inr (Or.inr (Or.inr ⟨b,hb,rfl⟩))

private theorem center (hi : 0 < i) (hh : ¬ H i) :
    slot P Q H (200*i) := by
  refine ⟨by omega,?_,?_,?_⟩
  · intro j _
    omega
  · intro j _
    omega
  · intro j hj
    have ne : i ≠ j := by rintro rfl; contradiction
    omega

theorem slot_P (hi : 0 < i) (hp : ¬ P i) (hh : ¬ H i) :
    slot P Q H (200*i-1) := by
  refine ⟨by omega,?_,?_,?_⟩
  · intro j hj
    have ne : i ≠ j := by rintro rfl; contradiction
    omega
  · intro j _
    omega
  · intro j hj
    have ne : i ≠ j := by rintro rfl; contradiction
    omega

theorem slot_Q (hi : 0 < i) (hq : ¬ Q i) (hh : ¬ H i) :
    slot P Q H (200*i-4) := by
  refine ⟨by omega,?_,?_,?_⟩
  · intro j _
    omega
  · intro j hj
    have ne : i ≠ j := by rintro rfl; contradiction
    omega
  · intro j hj
    have ne : i ≠ j := by rintro rfl; contradiction
    omega

theorem center_mem (hi : 0 < i) (hh : ¬ H i) :
    600*i ∈ basis P Q H := by
  rw [show 600*i = 3*(200*i) by omega]
  exact slot_mem (center hi hh)

private theorem center_out (hh : H i) : 600*i ∉ basis P Q H := by
  rintro (e | e | e | ⟨b, hb, e⟩) <;> try omega
  exact (hb.2.2.2 i hh).1 (by omega)

theorem columns (c : Columns P Q H) :
    readP (basis P Q H) = P ∧ readQ (basis P Q H) = Q ∧ readH (basis P Q H) = H := by
  refine ⟨?_,?_,?_⟩ <;> funext i <;> apply propext
  · constructor
    · rintro ⟨hi,mem,miss⟩
      by_contra hp
      have hh : ¬ H i := fun h => center_out h mem
      apply miss
      rw [show 600*i-3 = 3*(200*i-1) by omega]
      exact slot_mem (slot_P hi hp hh)
    · intro p
      have hi := Nat.pos_of_ne_zero (show i ≠ 0 from fun eq => c.p0 (eq ▸ p))
      refine ⟨hi,center_mem hi (c.ph i p),?_⟩
      rintro (e | e | e | ⟨b,hb,e⟩) <;> try omega
      exact (hb.2.1 i p).1 (by omega)
  · constructor
    · rintro ⟨hi,mem,miss⟩
      by_contra hq
      have hh : ¬ H i := fun h => center_out h mem
      apply miss
      rw [show 600*i-12 = 3*(200*i-4) by omega]
      exact slot_mem (slot_Q hi hq hh)
    · intro q
      have hi := Nat.pos_of_ne_zero (show i ≠ 0 from fun eq => c.q0 (eq ▸ q))
      refine ⟨hi,center_mem hi (c.qh i q),?_⟩
      rintro (e | e | e | ⟨b,hb,e⟩) <;> try omega
      exact hb.2.2.1 i q (by omega)
  · constructor
    · rintro ⟨hi,miss⟩
      exact Classical.byContradiction fun hh => miss (center_mem hi hh)
    · intro h
      exact ⟨Nat.pos_of_ne_zero (fun eq => c.h0 (eq ▸ h)), center_out h⟩

private theorem residue (pos : 0 < b) (bad : ¬ slot P Q H b) :
    b%200 = 0 ∨ b%200 = 199 ∨ b%200 = 198 ∨ b%200 = 196 ∨
    b%200 = 195 ∨ b%200 = 192 := by
  by_contra missing
  apply bad
  refine ⟨pos,?_,?_,?_⟩ <;> intro j _ <;> omega

theorem slot_prefix (pos : 0 < b) (small : b ≤ 8) : slot P Q H b := by
  by_contra bad
  have := residue pos bad
  omega

theorem slot_three (hi : 0 < i) : slot P Q H (200*i-3) := by
  by_contra bad
  have := residue (by omega) bad
  omega

/-- Among four consecutive positive indices one slot is present. -/
theorem slot_near (P Q H : ℕ → Prop) (b : ℕ) (large : 9 ≤ b) :
    ∃ k, b-4 ≤ k ∧ k < b ∧ slot P Q H k := by
  by_contra miss
  have poor (k : ℕ) (lo : b-4 ≤ k) (hi : k < b) : ¬ slot P Q H k :=
    fun hk => miss ⟨k,lo,hi,hk⟩
  have h1 := residue (by omega) (poor (b-1) (by omega) (by omega))
  have h2 := residue (by omega) (poor (b-2) (by omega) (by omega))
  have h3 := residue (by omega) (poor (b-3) (by omega) (by omega))
  have h4 := residue (by omega) (poor (b-4) (by omega) (by omega))
  omega

/-- The three distinct-tag offsets can all be missing only at a centre. -/
theorem slot_choice (P Q H : ℕ → Prop) (b : ℕ) (hb : 6 ≤ b) :
    slot P Q H (b-1) ∨ slot P Q H (b-4) ∨ slot P Q H (b-5) ∨ b%200 = 0 := by
  by_cases a : slot P Q H (b-1)
  · exact Or.inl a
  by_cases d : slot P Q H (b-4)
  · exact Or.inr (Or.inl d)
  by_cases e : slot P Q H (b-5)
  · exact Or.inr (Or.inr (Or.inl e))
  have h1 := residue (by omega) a
  have h4 := residue (by omega) d
  have h5 := residue (by omega) e
  exact Or.inr (Or.inr (Or.inr (by omega)))

end Erdos338.Four.Lens
