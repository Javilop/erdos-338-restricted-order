import PairDecision

/-!
The four predicates are determined by the basis itself. The criterion
uses no extra presentation or parameter. The two possible exact
restricted orders on this class are three and four.
-/
set_option autoImplicit false
namespace Erdos338.Four.Pair
open Finset
noncomputable section

def readP (A : Set ℕ) (n : ℕ) : Prop := 0 < n ∧ 120*n ∉ A
def readQ (A : Set ℕ) (n : ℕ) : Prop := 0 < n ∧ 120*n+3 ∉ A
def readE (A : Set ℕ) (n : ℕ) : Prop := 120*n+31 ∈ A
def readW (A : Set ℕ) (n : ℕ) : Prop := 120*n+72 ∈ A

def fromSet (A : Set ℕ) : Prop := criterion (readP A) (readQ A) (readE A) (readW A)

variable {P Q E W : ℕ → Prop}

/-- Only the two primary columns start at index one. -/
theorem readBack (p0 : ¬P 0) (q0 : ¬Q 0) :
    readP (basis P Q E W) = P ∧ readQ (basis P Q E W) = Q ∧
    readE (basis P Q E W) = E ∧ readW (basis P Q E W) = W := by
  refine ⟨?_,?_,?_,?_⟩ <;> funext n <;> apply propext
  · constructor
    · rintro ⟨hn,miss⟩
      by_contra pn
      have c : column P Q W (40*n) := by
        unfold column
        rw [show 40*n/40=n by omega]
        exact ⟨by omega,by omega,by omega,by omega,fun _ => pn,
          by intros; omega,by intros; omega,by intros; omega⟩
      exact miss (Or.inr (Or.inr (Or.inr (Or.inr ⟨_,c,by omega⟩))))
    · intro pn
      have hn : n ≠ 0 := fun e => p0 (e ▸ pn)
      refine ⟨by omega,?_⟩
      rintro (t|t|t|⟨_,_,t⟩|⟨b,h,e⟩) <;> try omega
      have first := h.2.2.2.2.1 (by omega)
      exact first ((show n = b/40 by omega) ▸ pn)
  · constructor
    · rintro ⟨hn,miss⟩
      by_contra qn
      have c : column P Q W (40*n+1) := by
        unfold column
        rw [show (40*n+1)/40=n by omega]
        exact ⟨by omega,by omega,by omega,by omega,by intros; omega,
          fun _ _ => qn,by intros; omega,by intros; omega⟩
      exact miss (Or.inr (Or.inr (Or.inr (Or.inr ⟨_,c,by omega⟩))))
    · intro qn
      have hn : n ≠ 0 := fun e => q0 (e ▸ qn)
      refine ⟨by omega,?_⟩
      rintro (t|t|t|⟨_,_,t⟩|⟨b,h,e⟩) <;> try omega
      have second := h.2.2.2.2.2.1 (by omega) (by omega)
      exact second ((show n = b/40 by omega) ▸ qn)
  · constructor
    · rintro (t|t|t|⟨u,eu,t⟩|⟨_,_,t⟩) <;> try omega
      exact (show u=n by omega) ▸ eu
    · intro h
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_,h,rfl⟩)))
  · constructor
    · rintro (t|t|t|⟨_,_,t⟩|⟨b,h,e⟩) <;> try omega
      have := h.2.2.2.2.2.2.2 (by omega)
      exact (show b/40=n by omega) ▸ this
    · intro wn
      have c : column P Q W (40*n+24) := by
        unfold column
        rw [show (40*n+24)/40=n by omega]
        exact ⟨by omega,by omega,by omega,by omega,by intros; omega,
          by intros; omega,by intros; omega,fun _ => wn⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_,c,by omega⟩)))

theorem fromSet_iff (hp : B4 P) (hq : B4 Q) (p0 : ¬P 0) (q0 : ¬Q 0) :
    restrictedOrder (basis P Q E W) = basisOrder (basis P Q E W) ↔
      fromSet (basis P Q E W) := by
  obtain ⟨a,b,c,d⟩ := readBack (E:=E) (W:=W) p0 q0
  unfold fromSet
  rw [a,b,c,d]
  exact decision hp hq

theorem orderValue (P Q E W : ℕ → Prop) :
    basisOrder (basis P Q E W) = 3 := by
  have up : basisOrder (basis P Q E W) ≤ ((3 : ℕ) : ℕ∞) :=
    basisOrder_le (ordinary P Q E W)
  have dn : ((3 : ℕ) : ℕ∞) ≤ basisOrder (basis P Q E W) :=
    le_iInf fun t => le_iInf fun h =>
      ENat.natCast_le_natCast.mpr (leastThree P Q E W t h)
  simpa using le_antisymm up dn

/-- Four distinct terms cover the extra progression even when no
word is available. The proof of the budget-three bound is separate. -/
theorem fourTerms (P Q E W : ℕ → Prop) : HasRestrictedOrder (basis P Q E W) 4 := by
  apply Filter.eventually_atTop.mpr
  refine ⟨3,?_⟩
  intro n hn
  rcases rows P Q E W n hn with ⟨s,a,b,c⟩|⟨i,hi,rfl⟩
  · exact ⟨s,a,by omega,c⟩
  have a : 3 ∈ basis P Q E W := by
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨1,?_,rfl⟩)))
    unfold column
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> intros <;> omega
  have b : 4 ∈ basis P Q E W := Or.inr (Or.inl rfl)
  have c : 10 ∈ basis P Q E W := Or.inr (Or.inr (Or.inl rfl))
  let v := 3*(40*i-1)
  have d : v ∈ basis P Q E W := by
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨40*i-1,?_,rfl⟩)))
    unfold column
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> intros <;> omega
  have va : 3 ≠ v := by unfold v; omega
  have vb : 4 ≠ v := by unfold v; omega
  have vc : 10 ≠ v := by unfold v; omega
  refine ⟨{3,4,10,v},by simp [a,b,c,d],by simp [va,vb,vc],?_⟩
  rw [sum_insert (show 3 ∉ ({4,10,v} : Finset ℕ) by simp [va]),
      sum_insert (show 4 ∉ ({10,v} : Finset ℕ) by simp [vb]),sum_pair vc]
  unfold v line
  omega

theorem exactOrders (hp : B4 P) (hq : B4 Q) (p0 : ¬P 0) (q0 : ¬Q 0) :
    basisOrder (basis P Q E W) = 3 ∧
    (restrictedOrder (basis P Q E W) = 3 ↔ fromSet (basis P Q E W)) ∧
    (restrictedOrder (basis P Q E W) = 4 ↔ ¬fromSet (basis P Q E W)) := by
  have eq := fromSet_iff (E:=E) (W:=W) hp hq p0 q0
  rw [orderValue] at eq
  refine ⟨orderValue _ _ _ _,eq,?_,?_⟩
  · intro four yes
    have := eq.mpr yes
    rw [four] at this
    contradiction
  · intro no
    have up := restrictedOrder_le (fourTerms P Q E W)
    have dn : ((4 : ℕ) : ℕ∞) ≤ restrictedOrder (basis P Q E W) := by
      refine le_iInf fun t => le_iInf fun h => ENat.natCast_le_natCast.mpr ?_
      by_contra! less
      have small := (restrictedOrder_le h).trans (ENat.natCast_le_natCast.mpr (show t ≤ 3 by omega))
      have low := ordinary_le_restricted (basis P Q E W)
      rw [orderValue] at low
      apply no
      apply eq.mp
      exact le_antisymm (by simpa using small) low
    simpa using le_antisymm up dn

end
end Erdos338.Four.Pair
