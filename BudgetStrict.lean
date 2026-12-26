import FiniteStrict

/-!
Sharp bounded ranks, with polarity made explicit. An upper bound h on
ordinary order differs from specifying that the ordinary order is exactly h.
-/
set_option autoImplicit false
noncomputable section
namespace Erdos338.Rank.Diagonal

variable {C : ℕ → Set Tape} {n h : ℕ}

theorem odd_length (hm : Monotone C) (odd : n%2=1) :
    front n C = firstEven C n := by
  ext x
  constructor
  · rintro ⟨i,hi,⟨u,v⟩,p⟩
    have e : 2*(i/2)=i := by omega
    refine ⟨i/2,by omega,?_,?_⟩
    · rwa [e]
    by_cases zero : i/2=0
    · exact Or.inl zero
    exact Or.inr (v _ (by omega))
  rintro ⟨k,lt,u,v⟩
  refine ⟨2*k,lt,⟨u,?_⟩,by omega⟩
  intro j hj p
  exact (v.resolve_left (by omega)) (hm (show j≤2*k-1 by omega) p)

theorem even_length (hm : Monotone C) (even : n%2=0) :
    (front n C)ᶜ = dualEven C n := by
  ext x
  change (¬ x ∈ front n C) ↔ ¬ _
  apply not_congr
  constructor
  · rintro ⟨i,hi,⟨u,v⟩,p⟩
    have e : 2*(i/2)+1=i := by omega
    exact ⟨i/2,by omega,e.symm ▸ u,v _ (by omega)⟩
  rintro ⟨k,lt,u,v⟩
  exact ⟨2*k+1,lt,⟨u,fun j l p => v (hm (show j≤2*k by omega) p)⟩,by omega⟩

/-- Global locus with ordinary order at most h. -/
theorem bounded_strict (hh : 2 ≤ h) :
    D (2*h-3) (boundedEqual h) ∧ ¬ D (2*h-3) (boundedEqual h)ᶜ := by
  constructor
  · obtain ⟨C,hm,hf,e⟩ := upper_finite h hh
    exact ⟨C,hm,hf,e.trans (odd_length hm (by omega)).symm⟩
  intro bad
  obtain ⟨f,hc,e,_⟩ := lower_finite universal_mono universal_F hh
  apply front_nondual (2*h-3)
  rw [odd_length universal_mono (by omega),e]
  exact finite_preimage bad hc

def agreesOrdinary (h : ℕ) (A : Set Tape) : Prop :=
  ∀ x, HasOrder (toSet x) h → (x ∈ equalOrder ↔ x ∈ A)

def agreesRestricted (h : ℕ) (A : Set Tape) : Prop :=
  ∀ x, HasRestrictedOrder (toSet x) h → (x ∈ equalOrder ↔ x ∈ A)

/-- A bound on the ordinary order, now as a promise. -/
theorem ordinary_promise_strict (hh : 2 ≤ h) :
    (∃ A, D (2*h-3) A ∧ agreesOrdinary h A) ∧
    ∀ B, D (2*h-3) B → ¬ agreesOrdinary h Bᶜ := by
  refine ⟨⟨boundedEqual h,(bounded_strict hh).1,?_⟩,?_⟩
  · exact fun _ p => ⟨fun q => ⟨p,q⟩,fun q => q.2⟩
  intro B hB g
  obtain ⟨f,hc,e,r⟩ := lower_finite universal_mono universal_F hh
  apply front_nondual (2*h-3)
  rw [odd_length universal_mono (by omega),e]
  have id : (f ⁻¹' boundedEqual h)ᶜ = f ⁻¹' B := by
    ext x
    change (¬ (HasOrder (toSet (f x)) h ∧ f x ∈ equalOrder)) ↔ f x ∈ B
    have p := (r x).1
    have w : f x ∈ equalOrder ↔ f x ∉ B := g _ p
    rw [w]
    simp [p]
  rw [id]
  exact finite_preimage hB hc

/-- A bound on the restricted order reverses the polarity. At h=2 this is
the dual of level zero, which accepts every input in the promised domain. -/
theorem restricted_promise_strict (hh : 2 ≤ h) :
    (∃ A, D (2*h-4) A ∧ agreesRestricted h Aᶜ) ∧
    ∀ B, D (2*h-4) B → ¬ agreesRestricted h B := by
  constructor
  · obtain ⟨C,hm,hf,e⟩ := upper_promise hh
    refine ⟨front (2*h-4) C,⟨C,hm,hf,rfl⟩,?_⟩
    rw [even_length hm (by omega)]
    exact e
  intro B hB g
  obtain ⟨f,hc,e,r⟩ := lower_promise universal_mono universal_F hh
  apply front_nondual (2*h-4)
  have id : f ⁻¹' equalOrder = f ⁻¹' B := Set.ext fun x => g _ (r x)
  rw [even_length universal_mono (by omega),e,id]
  exact finite_preimage hB hc

end Erdos338.Rank.Diagonal
end
