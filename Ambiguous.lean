import Interlace

/-! Characterization of all pullbacks for which the input to the order
    problem is promised to be a basis. -/
noncomputable section
namespace Erdos338.Rank

def Ambiguous (A : Set Tape) := DifferenceOmega A ∧ DifferenceOmega Aᶜ

theorem covered_chain {A : Set Tape} (ha : Ambiguous A) :
    ∃ C : ℕ → Set Tape, Monotone C ∧ (∀ j, Fsigma (C j)) ∧
      (∀ x, ∃ n, x ∈ C n) ∧ A = firstOdd C := by
  obtain ⟨⟨C,hc,hf,rfl⟩,⟨D,hd,hg,he⟩⟩ := ha
  exact ⟨interlace C D,interlace_mono hc hd,interlace_F hf hg,
    fun x => (interlace_entry hc hd he x).1,
    Set.ext fun x => (interlace_entry hc hd he x).2.symm⟩

theorem F_preimage {A : Set Tape} (h : Fsigma A) {f : Tape → Tape} (hc : Continuous f) :
    Fsigma (f ⁻¹' A) := by
  obtain ⟨F,hF,he⟩ := h
  exact ⟨fun i => f ⁻¹' F i, fun i => (hF i).preimage hc,fun x => he (f x)⟩

theorem exact_promise_upper {A : Set Tape} {f : Tape → Tape} (hc : Continuous f)
    (hb : ∀ x, ∃ h, HasOrder (toSet (f x)) h)
    (he : ∀ x, x ∈ A ↔ restrictedOrder (toSet (f x)) = basisOrder (toSet (f x))) :
    Ambiguous A := by
  let C := fun i => f ⁻¹' chain i
  have hm : Monotone C := fun _ _ h => Set.preimage_mono (chain_mono h)
  have hf : ∀ i, Fsigma (C i) := fun _ => F_preimage (chain_F _) hc
  have hfull : ∀ x, ∃ i, x ∈ C i := by
    intro x
    obtain ⟨j,hj⟩ := hb x
    refine ⟨2*j,Or.inl ?_⟩
    rwa [show 2*j/2 = j by omega]
  have hid : A = firstOdd C := by
    ext x
    rw [he]
    change _ ↔ f x ∈ firstOdd chain
    have hu : equalOrder = firstOdd chain := by
      exact upper_identity
    rw [← hu]
    exact ⟨fun hh => ⟨hb x,hh⟩,fun hh => hh.2⟩
  refine ⟨⟨C,hm,hf,hid⟩,lag C,lag_mono hm,lag_F hf,?_⟩
  rw [hid]
  exact Set.ext fun x => (lag_flip hm (hfull x)).symm

theorem exact_promise_lower {A : Set Tape} (ha : Ambiguous A) :
    ∃ f : Tape → Tape, Continuous f ∧
      (∀ x, ∃ h, HasOrder (toSet (f x)) h ∧ HasRestrictedOrder (toSet (f x)) (h+1)) ∧
      ∀ x, x ∈ A ↔ restrictedOrder (toSet (f x)) = basisOrder (toSet (f x)) := by
  obtain ⟨C,hm,hf,hb,rfl⟩ := covered_chain ha
  obtain ⟨f,hc,he,hu⟩ := encode_chain hm hf
  have hs : ∀ x, ∃ h, HasOrder (toSet (f x)) h ∧ HasRestrictedOrder (toSet (f x)) (h+1) := by
    intro x
    obtain ⟨i,hi⟩ := hb x
    exact ⟨i+2,(hu x i).1.mpr (hm (show i ≤ 2*i by omega) hi),
      (hu x i).2.mpr (hm (show i ≤ 2*i+1 by omega) hi)⟩
  refine ⟨f,hc,hs,?_⟩
  intro x
  rw [he,Set.mem_preimage]
  obtain ⟨k,hk,_⟩ := hs x
  exact ⟨fun hh => hh.2,fun hh => ⟨⟨k,hk⟩,hh⟩⟩

/-- All and only ambiguous pullbacks are possible with the promise of
    finite ordinary order. No uniform bound on that order is supplied. -/
theorem exact_promise_rank (A : Set Tape) :
    (DifferenceOmega A ∧ DifferenceOmega Aᶜ) ↔
      ∃ f : Tape → Tape, Continuous f ∧ (∀ x, ∃ h, HasOrder (toSet (f x)) h) ∧
        ∀ x, x ∈ A ↔ restrictedOrder (toSet (f x)) = basisOrder (toSet (f x)) := by
  constructor
  · intro ha
    obtain ⟨f,hc,hb,he⟩ := exact_promise_lower ha
    exact ⟨f,hc,fun x => by obtain ⟨h,hh,_⟩ := hb x; exact ⟨h,hh⟩,he⟩
  rintro ⟨f,hc,hb,he⟩
  exact exact_promise_upper hc hb he

end Erdos338.Rank
