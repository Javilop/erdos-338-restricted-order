import Universal

/-!
One increasing Fσ chain whose membership vector agrees somewhere with
that of every increasing Fσ chain. Its odd-entry limit is not self-dual.
Nonbases are outside the global equality locus.
-/
set_option autoImplicit false
noncomputable section
namespace Erdos338.Rank.Diagonal

/-- Only a finite union is taken at each stage. -/
def universal (j : ℕ) : Set Tape := {x | ∃ i ≤ j, x ∈ question i}

theorem universal_mono : Monotone universal := by
  rintro i j h x ⟨k,hk,p⟩
  exact ⟨k,hk.trans h,p⟩

theorem universal_F (j : ℕ) : Fsigma (universal j) := by
  induction j with
  | zero =>
    have e : universal 0 = question (0:ℕ) := by ext x; simp [universal]
    rw [e]
    exact question_F _
  | succ j ih =>
    have e : universal (j+1) = universal j ∪ question (j+1) := by
      ext x
      constructor
      · rintro ⟨k,hk,p⟩
        rcases (show k≤j ∨ k=j+1 by omega) with u|u
        · exact Or.inl ⟨k,u,p⟩
        exact Or.inr (u ▸ p)
      rintro (⟨k,u,p⟩|p)
      · exact ⟨k,by omega,p⟩
      exact ⟨j+1,le_rfl,p⟩
    rw [e]
    exact union_F ih (question_F _)

theorem match_chain {C : ℕ → Set Tape} (hm : Monotone C)
    (hf : ∀ i, Fsigma (C i)) :
    ∃ x : Tape, ∀ i, x ∈ universal i ↔ x ∈ C i := by
  obtain ⟨x,p⟩ := simultaneous C hf
  refine ⟨x,?_⟩
  intro i
  constructor
  · rintro ⟨j,hj,h⟩
    exact hm hj ((p j).mp h)
  exact fun h => ⟨i,le_rfl,(p i).mpr h⟩

theorem limit_positive : DifferenceOmega (firstOdd universal) :=
  ⟨universal,universal_mono,universal_F,rfl⟩

theorem limit_nondual : ¬ DifferenceOmega (firstOdd universal)ᶜ := by
  rintro ⟨C,hm,hf,e⟩
  obtain ⟨x,same⟩ := match_chain hm hf
  have p : x ∈ firstOdd universal ↔ x ∈ firstOdd C := by
    constructor
    · rintro ⟨i,h,h'⟩
      exact ⟨i,(same _).mp h,fun v => h' ((same _).mpr v)⟩
    · rintro ⟨i,h,h'⟩
      exact ⟨i,(same _).mpr h,fun v => h' ((same _).mp v)⟩
  rw [← e] at p
  exact not_iff_self p.symm

theorem omega_preimage {A : Set Tape} (h : DifferenceOmega A)
    {f : Tape → Tape} (hc : Continuous f) : DifferenceOmega (f ⁻¹' A) := by
  obtain ⟨C,hm,hf,rfl⟩ := h
  exact ⟨fun i => f ⁻¹' C i,fun _ _ lt => Set.preimage_mono (hm lt),
    fun _ => F_preimage (hf _) hc,rfl⟩

/-- The entire global membership statement includes the basis hypothesis. -/
theorem sharp_global :
    DifferenceOmega equalOrder ∧ ¬ DifferenceOmega equalOrderᶜ := by
  refine ⟨exact_global_rank.1,?_⟩
  intro hd
  obtain ⟨f,hc,h⟩ := exact_global_rank.2 _ limit_positive
  have e : firstOdd universal = f ⁻¹' equalOrder := Set.ext h
  apply limit_nondual
  rw [e]
  exact omega_preimage hd hc

end Erdos338.Rank.Diagonal
end
