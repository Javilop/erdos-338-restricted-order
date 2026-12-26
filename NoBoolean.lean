import Universal

/-!
A direct finite Boolean hierarchy obstruction on the promise of being an
additive basis. This uses the proved continuous reduction, not a quoted
strictness theorem for the difference hierarchy.
-/
set_option autoImplicit false
noncomputable section
namespace Erdos338.Rank.Diagonal
open Finset
open scoped Classical

variable {n : ℕ}

theorem inter_F {A B : Set Tape} (ha : Fsigma A) (hb : Fsigma B) : Fsigma (A ∩ B) := by
  obtain ⟨C,hC,e⟩ := ha
  obtain ⟨D,hD,f⟩ := hb
  refine ⟨fun i => C i.unpair.1 ∩ D i.unpair.2,
    fun i => (hC _).inter (hD _),fun x => ?_⟩
  rw [Set.mem_inter_iff,e,f]
  constructor
  · rintro ⟨⟨a,p⟩,⟨b,q⟩⟩
    exact ⟨a.pair b,by simpa only [Nat.unpair_pair] using (show x ∈ C a ∩ D b from ⟨p,q⟩)⟩
  rintro ⟨i,p,q⟩
  exact ⟨⟨_,p⟩,⟨_,q⟩⟩

theorem finite_inter_F (F : Fin n → Set Tape) (hf : ∀ i, Fsigma (F i)) (S : Finset (Fin n)) :
    Fsigma {x | ∀ i ∈ S, x ∈ F i} := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => Set.univ,fun _ => isClosed_univ,fun x => by simp⟩
  | @insert a S _ ih =>
    have e : {x | ∀ i ∈ insert a S, x ∈ F i} = F a ∩ {x | ∀ i ∈ S, x ∈ F i} := by
      ext x
      simp
    rw [e]
    exact inter_F (hf a) ih

theorem finite_union_F {I : Type} (F : I → Set Tape) (hf : ∀ i, Fsigma (F i)) (S : Finset I) :
    Fsigma {x | ∃ i ∈ S, x ∈ F i} := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅,fun _ => isClosed_empty,fun x => by simp⟩
  | @insert a S _ ih =>
    have e : {x | ∃ i ∈ insert a S, x ∈ F i} = F a ∪ {x | ∃ i ∈ S, x ∈ F i} := by
      ext x
      simp
    rw [e]
    exact union_F (hf a) ih

def yes (F : Fin n → Set Tape) (x : Tape) : Finset (Fin n) :=
  univ.filter fun i => x ∈ F i

theorem mem_yes (F : Fin n → Set Tape) (x : Tape) (i : Fin n) :
    i ∈ yes F x ↔ x ∈ F i := by simp [yes]

/-- Every subset of an n-bit truth table is allowed, with no effectiveness
condition on the decision rule or the closed pieces of the queries. -/
def stamp (P : Finset (Fin n) → Prop) (s : Finset (Fin n)) : ℕ :=
  2 * (n - s.card) + if P s then 1 else 0

def level (P : Finset (Fin n) → Prop) (F : Fin n → Set Tape) (j : ℕ) : Set Tape :=
  {x | ∃ s : Finset (Fin n), stamp P s ≤ j ∧ ∀ i ∈ s, x ∈ F i}

theorem level_F (P : Finset (Fin n) → Prop) (F : Fin n → Set Tape)
    (hf : ∀ i, Fsigma (F i)) (j : ℕ) : Fsigma (level P F j) := by
  let G := fun s : Finset (Fin n) => {x | ∀ i ∈ s, x ∈ F i}
  let U := (univ : Finset (Finset (Fin n))).filter fun s => stamp P s ≤ j
  have e : level P F j = {x | ∃ s ∈ U, x ∈ G s} := by
    ext x
    simp [level,U,G]
  rw [e]
  exact finite_union_F G (finite_inter_F F hf) U

theorem increasing (P : Finset (Fin n) → Prop) (F : Fin n → Set Tape) :
    Monotone (level P F) := by
  intro i j ij x h
  obtain ⟨s,a,b⟩ := h
  exact ⟨s,a.trans ij,b⟩

/-- At first entry all true questions and no other questions are selected. -/
theorem first (P : Finset (Fin n) → Prop) (F : Fin n → Set Tape) (x : Tape) :
    starts (level P F) x (stamp P (yes F x)) := by
  refine ⟨⟨yes F x,le_rfl,fun i p => (mem_yes _ _ _).mp p⟩,?_⟩
  rintro j lt ⟨s,p,q⟩
  have sub : s ⊆ yes F x := fun i z => (mem_yes F x i).mpr (q i z)
  by_cases same : s = yes F x
  · rw [same] at p
    exact lt.not_ge p
  have less := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,same⟩)
  have bound : (yes F x).card ≤ n := by simpa using card_le_univ (yes F x)
  unfold stamp at p lt
  split_ifs at p lt <;> omega

theorem boolean_rank (P : Finset (Fin n) → Prop) (F : Fin n → Set Tape)
    (hf : ∀ i, Fsigma (F i)) : DifferenceOmega {x | P (yes F x)} := by
  refine ⟨level P F,increasing P F,level_F P F hf,?_⟩
  ext x
  rw [start_parity (increasing P F) (first P F x)]
  change P (yes F x) ↔ _
  unfold stamp
  split_ifs <;> simp_all

theorem boolean_ambiguous (P : Finset (Fin n) → Prop) (F : Fin n → Set Tape)
    (hf : ∀ i, Fsigma (F i)) : Ambiguous {x | P (yes F x)} :=
  ⟨boolean_rank P F hf,boolean_rank (fun s => ¬P s) F hf⟩

/-- No finite Boolean rule for Fσ predicates can agree with equality on every
basis. This even supplies a counterexample for each proposed rule. -/
theorem no_boolean (P : Finset (Fin n) → Prop) (F : Fin n → Set Tape)
    (hf : ∀ i, Fsigma (F i)) :
    ∃ x : Tape, (∃ h, HasOrder (toSet x) h) ∧
      ¬ (restrictedOrder (toSet x) = basisOrder (toSet x) ↔ P (yes F x)) := by
  let D := {z : Tape | ¬P (yes question z)}
  have low : Ambiguous D := boolean_ambiguous (fun s => ¬P s) question question_F
  obtain ⟨f,cont,bases,correct⟩ := (exact_promise_rank D).mp low
  obtain ⟨z,code⟩ := simultaneous (fun i => f ⁻¹' F i) (fun i => F_preimage (hf i) cont)
  have same : yes question z = yes F (f z) := by
    ext i
    rw [mem_yes,mem_yes]
    exact code i
  refine ⟨f z,bases z,?_⟩
  intro rule
  have impossible : ¬P (yes question z) ↔ P (yes F (f z)) := (correct z).trans rule
  rw [same] at impossible
  exact not_iff_self impossible


/-- The first point of entry has parity opposite to n, the increasing
Hausdorff convention on a chain of length n. Inputs that never enter are out. -/
def finiteDifference (F : Fin n → Set Tape) : Set Tape :=
  {x | ∃ i : Fin n, i.val % 2 ≠ n % 2 ∧ x ∈ F i ∧ ∀ j < i, x ∉ F j}

/-- The obstruction holds a fortiori on increasing chains. We do not need
monotonicity even when a value of n is provided to the proposed rule. -/
theorem finite_and_dual (F : Fin n → Set Tape) (hf : ∀ i, Fsigma (F i)) (b : Bool) :
    ∃ x : Tape, (∃ h, HasOrder (toSet x) h) ∧
      ¬ (restrictedOrder (toSet x) = basisOrder (toSet x) ↔
        x ∈ (if b then (finiteDifference F)ᶜ else finiteDifference F)) := by
  let Q := fun s : Finset (Fin n) => ∃ i : Fin n, i.val % 2 ≠ n % 2 ∧ i ∈ s ∧
    ∀ j < i, j ∉ s
  let P := fun s => if b then ¬ Q s else Q s
  obtain ⟨x,h,fail⟩ := no_boolean P F hf
  refine ⟨x,h,?_⟩
  have eq : Q (yes F x) ↔ x ∈ finiteDifference F := by
    simp only [Q,mem_yes,finiteDifference,Set.mem_ofPred_eq]
  cases b <;> simpa only [P,Bool.false_eq_true,ite_false,ite_true,eq,Set.mem_compl_iff] using fail

/-- An elementary class of Fσ tests covered by the theorem. -/
def eventual (T : ℕ → Set Tape) : Set Tape :=
  {x | ∃ N : ℕ, ∀ m ≥ N, x ∈ T m}

theorem eventual_F (T : ℕ → Set Tape)
    (locality : ∀ m, ∃ s, ∀ x y, agree s x y → (x ∈ T m ↔ y ∈ T m)) :
    Fsigma (eventual T) := by
  have hc (m : ℕ) : IsClosed (T m) := by
    obtain ⟨s,h⟩ := locality m
    exact closed_local s (fun x y p => (h x y p).mpr)
  exact ⟨tailSet T,tailClosed hc,fun _ => Iff.rfl⟩

/-- Each cell can be evaluated at any finite precision depending on m.
An infinitely-often question is the negation of the corresponding eventual
question on the complementary finite tests. -/
theorem no_tail_rule (P : Finset (Fin n) → Prop) (T : Fin n → ℕ → Set Tape)
    (locality : ∀ i m, ∃ s, ∀ x y, agree s x y → (x ∈ T i m ↔ y ∈ T i m)) :
    ∃ x : Tape, (∃ h, HasOrder (toSet x) h) ∧
      ¬ (restrictedOrder (toSet x) = basisOrder (toSet x) ↔
        P (univ.filter fun i => ∃ N : ℕ, ∀ m ≥ N, x ∈ T i m)) :=
  no_boolean P (fun i => eventual (T i)) (fun i => eventual_F _ (locality i))

end Erdos338.Rank.Diagonal
end
