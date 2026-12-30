import ShiftPeriod
import ShiftDecision

/-!
For periodic input, one finite translate suffices. The starting index
is read from the first column by inspecting successive first slots.
The period bound can also be fixed for the subclass, for instance one.
-/
set_option autoImplicit false
namespace Erdos338.Four.Pair.Shift

variable {N b T : ℕ} {Z Q : ℕ → Prop}

def start (A : Set ℕ) (s : ℕ) : Prop :=
  readP A (pp s 0) ∧ ∀ i < s, ¬readP A (pp i 0)

def probe (A : Set ℕ) (T : ℕ) : Prop :=
  ∃ s, start A s ∧ (neighbours (readP A) (readQ A) (2*(s+T))).card = 0

theorem start_iff (h : ¬Q 0) {s : ℕ} : start (family N Q) s ↔ s = N := by
  have slot (i : ℕ) : readP (family N Q) (pp i 0) ↔ N ≤ i := by
    rw [(columns (N:=N) h).1]
    constructor
    · rintro ⟨j,l,nj,hl,eq⟩
      exact (locate_cell (Nat.zero_le _) hl eq).symm ▸ nj
    · exact fun ni => ⟨i,0,ni,Nat.zero_le _,rfl⟩
  simp only [start,slot]
  constructor
  · rintro ⟨ns,hmin⟩
    exact le_antisymm (le_of_not_gt (fun lt => hmin N lt le_rfl)) ns
  · rintro rfl
    exact ⟨le_rfl,fun _ lt => not_le.mpr lt⟩

theorem read_probe (h : ¬Q 0) : probe (family N Q) T ↔
    (neighbours (source N) Q (2*(N+T))).card = 0 := by
  obtain ⟨p,q⟩ := columns (N:=N) h
  simp only [probe,start_iff h,p,q,exists_eq_left]

theorem finite_decision (hq : Layout comb N b Z Q) (ht : 0 < T)
    (per : ∀ i ≥ N, Z (i+T) ↔ Z i) :
    basisOrder (family N Q) = 3 ∧
    (restrictedOrder (family N Q) = 3 ↔ probe (family N Q) T) ∧
    (restrictedOrder (family N Q) = 4 ↔ ¬probe (family N Q) T) ∧
    (probe (family N Q) T → ∀ x : ℕ → ℕ, StrictMono x → tetrahedron (family N Q) 3 x 9) := by
  have rate0 (yes : probe (family N Q) T) : rate (family N Q) 0 :=
    (read_rate hq.pos).mpr ((periodic hq ht per).mp ((read_probe hq.pos).mp yes))
  have small (yes : probe (family N Q) T) := positive hq (rate0 yes)
  have large (no : ¬probe (family N Q) T) : restrictedOrder (family N Q) = 4 :=
    four hq (periodic_bad hq ht per (fun ok => no ((read_probe hq.pos).mpr ok)))
  refine ⟨(decision hq comb_clear).1,⟨?_,small⟩,⟨?_,large⟩,fun h _ inc => game hq (rate0 h) inc⟩
  · intro yes
    by_contra no
    rw [large no] at yes
    contradiction
  · intro no yes
    rw [small yes] at no
    contradiction

/-- Each starting index gives two bases, even at the fixed period one.
Within each sequence the first-column reading separates all indices. -/
theorem both :
    ∃ U V : ℕ → Set ℕ, Function.Injective U ∧ Function.Injective V ∧
      ∀ n, start (U n) n ∧ start (V n) n ∧
        basisOrder (U n) = 3 ∧ basisOrder (V n) = 3 ∧
        restrictedOrder (U n) = 3 ∧ restrictedOrder (V n) = 4 ∧
        probe (U n) 1 ∧ ¬probe (V n) 1 ∧
        (∀ x : ℕ → ℕ, StrictMono x → tetrahedron (U n) 3 x 9) := by
  let A := fun (W : ℕ → Prop) n => family n (hub comb n 1 W)
  have lay (W : ℕ → Prop) n :=
    hub_minimal comb n (b:=1) W (by decide) (by decide)
  have first (W) (n s : ℕ) : start (A W n) s ↔ s = n :=
    start_iff (N:=n) (lay W n).pos
  have inj (W) : Function.Injective (A W) := by
    intro i j eq
    apply (first W j i).mp
    rw [← eq]
    exact (first W i i).mpr rfl
  let off := fun _ : ℕ => False
  let on' := fun _ : ℕ => True
  refine ⟨A off,A on',inj _,inj _,?_⟩
  intro n
  have yes := finite_decision (lay off n) (T:=1) (by decide) (by simp [off])
  have no := finite_decision (lay on' n) (T:=1) (by decide) (by simp [on'])
  have small := positive (lay off n) (sparse (lay off n) comb_clear (K:=0) (by simp [off]))
  have large := four (lay on' n) (fun m => ⟨m,le_rfl,True.intro⟩)
  have test := yes.2.1.mp small
  exact ⟨(first off n n).mpr rfl, (first on' n n).mpr rfl,yes.1,no.1,small,large,
    test,no.2.2.1.mp large,yes.2.2.2 test⟩

end Erdos338.Four.Pair.Shift
