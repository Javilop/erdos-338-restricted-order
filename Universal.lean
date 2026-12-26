import Ambiguous

/-!
For each countable index type there is a fixed family of Fσ questions
which agrees, at some point, with any given family with those indices.
The point is a code for closed pieces of the given sets.
-/
set_option autoImplicit false
noncomputable section
namespace Erdos338.Rank.Diagonal
open Finset
open scoped Classical

variable {ι : Type} [Countable ι]

def word (s : ℕ) (x : Tape) := (range s).filter fun j => x j = true

theorem word_iff {s : ℕ} {x y : Tape} : word s x = word s y ↔ agree s x y := by
  constructor
  · intro h j hj
    have e : j ∈ word s x ↔ j ∈ word s y := by rw [h]
    apply Bool.eq_iff_iff.mpr
    simpa [word,hj] using e
  intro h
  ext i
  simp only [word,mem_filter,mem_range]
  by_cases z : i < s
  · rw [h i z]
  simp [z]

abbrev Slot (ι : Type) := ι × ℕ × ℕ × Finset ℕ

def slot (ι : Type) [Countable ι] : Slot ι → ℕ :=
  (Countable.exists_injective_nat (Slot ι)).choose

theorem injective (ι : Type) [Countable ι] : Function.Injective (slot ι) :=
  (Countable.exists_injective_nat (Slot ι)).choose_spec

def live (i : ι) (l : ℕ) : Set Tape :=
  {x | ∀ s : ℕ, x (slot ι (i,l,s,word s x)) = true}

def question (i : ι) : Set Tape :=
  {x | ∃ l : ℕ, x ∈ live i l}

theorem closed_live (i : ι) (l : ℕ) : IsClosed (live i l) := by
  rw [← isOpen_compl_iff,isOpen_iff_forall_mem_open]
  intro x hx
  change ¬ ∀ s, x (slot ι (i,l,s,word s x)) = true at hx
  obtain ⟨s,bad⟩ := not_forall.mp hx
  let j := slot ι (i,l,s,word s x)
  let r := max s (j+1)
  refine ⟨{y : Tape | agree r x y},?_,cylinder_open r x,fun _ _ => rfl⟩
  intro y same liveY
  have b := liveY s
  have w := word_iff.mpr (agree_initial same (show s ≤ r from le_max_left _ _))
  rw [← w] at b
  exact bad ((same j (Nat.lt_of_lt_of_le (Nat.lt_succ_self j) (le_max_right _ _))).trans b)

theorem question_F (i : ι) : Fsigma (question i) :=
  ⟨live i,closed_live i,fun _ => Iff.rfl⟩

def label (C : ι → ℕ → Set Tape) (z : Slot ι) : Prop :=
  ∃ y ∈ C z.1 z.2.1, word z.2.2.1 y = z.2.2.2

def code (C : ι → ℕ → Set Tape) : Tape :=
  fun j => decide (∃ z, slot ι z = j ∧ label C z)

theorem read (C : ι → ℕ → Set Tape) (z : Slot ι) :
    code C (slot ι z) = true ↔ label C z := by
  simp only [code,decide_eq_true_eq]
  constructor
  · rintro ⟨u,h,v⟩
    exact (injective ι h) ▸ v
  exact fun h => ⟨z,rfl,h⟩

/-- No effectivity assumption is imposed on the sets being coded. -/
theorem simultaneous (F : ι → Set Tape) (hf : ∀ i, Fsigma (F i)) :
    ∃ x : Tape, ∀ i, x ∈ question i ↔ x ∈ F i := by
  unfold Fsigma at hf
  choose C closed eq using hf
  refine ⟨code C,fun i => ?_⟩
  rw [eq i]
  constructor
  · rintro ⟨l,h⟩
    refine ⟨l,?_⟩
    by_contra outside
    obtain ⟨s,bad⟩ := out_prefix (closed i l) outside
    obtain ⟨y,hy,w⟩ := (read C (i,l,s,word s (code C))).mp (h s)
    exact bad y hy (word_iff.mp w.symm)
  rintro ⟨l,h⟩
  refine ⟨l,fun s => ?_⟩
  exact (read C (i,l,s,word s (code C))).mpr ⟨code C,h,rfl⟩

end Erdos338.Rank.Diagonal
end
