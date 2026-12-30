import ShiftEight
import ShiftMask
import ShiftPeriod
import ShiftDecision

/-!
Eight labels on the first two touching intervals. We add exactly two entries
from each of the first two cells to the second column. All eight labels
are collision totals. The five found by the finite obstruction fail to be
vertices, so this positive parameter does not force a clique at eight.
-/
set_option autoImplicit false
namespace Erdos338.Four.Pair.Shift
namespace Sharp
open Finset

def fourRows (n : ℕ) : Prop :=
  ∃ i k, i ≤ 1 ∧ k ≤ 1 ∧ n = pp i k

def Q : ℕ → Prop := extend comb 0 1 fourRows

private theorem inside (n : ℕ) (h : fourRows n) : source 0 n := by
  obtain ⟨i,k,_,hk,eq⟩ := h
  exact ⟨i,k,Nat.zero_le _,by omega,eq⟩

private theorem early {i k : ℕ} (hk : k ≤ i+1) (h : fourRows (pp i k)) :
    i ≤ 1 := by
  obtain ⟨j,l,hj,hl,eq⟩ := h
  have := locate_cell hk (show l ≤ j+1 by omega) eq
  omega

private theorem shares (i j k l : ℕ) (_ : 0 ≤ i) (_ : 0 ≤ j)
    (hk : k ≤ i+1) (hl : l ≤ j+1)
    (u : fourRows (pp i k)) (v : fourRows (pp j l)) : Touch comb i j := by
  have := early hk u
  have := early hl v
  simp only [Touch, comb]
  split <;> split <;> omega

private theorem commonTerm (i : ℕ) : 120*i+6 ∈ family 0 Q := by
  have slot : column (source 0) Q (fun _ => False) (40*i+2) := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> intros <;> omega
  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_,slot,by omega⟩)))

private theorem repeatedHigh (i : ℕ) :
    collision (family 0 Q) 3 (360*Eight.T i+18) := by
  let t := 120*Eight.T i+6
  have mem : t ∈ family 0 Q := commonTerm _
  have pos : 0 < t := by unfold t; omega
  refine ⟨{t,t,t},by simp [mem,pos],by simp,by simp,?_⟩
  simp [t]
  omega

/-- In the tail the label is three copies of the same multiple of three. -/
theorem collisions (i : ℕ) : collision (family 0 Q) 3 (Eight.x i) := by
  rcases i with _|_|_|_|_|i
  · have one : 1 ∈ family 0 Q := Or.inl rfl
    exact ⟨{1,1},by simp [one],by simp,by simp,by simp [Eight.x]⟩
  · exact repeated_line 0 Q (pp 0 0)
  · exact repeated_line 0 Q (pp 0 1)
  · exact repeated_line 0 Q (pp 1 0)
  · exact repeated_line 0 Q (pp 1 1)
  · exact repeatedHigh i

private theorem noTwo : 2 ∉ resSumset (family 0 Q) 3 := by
  rintro ⟨S,sub,_,total⟩
  have small : S ⊆ ({1} : Finset ℕ) := by
    intro n hn
    have le : n ≤ ∑ j ∈ S, j := by
      rw [← add_sum_erase S (fun j : ℕ => j) hn]
      exact Nat.le_add_right _ _
    apply mem_singleton.mpr
    rcases sub n hn with e | e | e | ⟨t,_,e⟩ | ⟨b,hb,e⟩
    · exact e
    · omega
    · omega
    · omega
    · have := hb.1
      omega
  have impossible : ∀ T ∈ ({1} : Finset ℕ).powerset, (∑ n ∈ T, n) ≠ 2 := by decide
  exact impossible S (mem_powerset.mpr small) total

private theorem noRow (i k : ℕ) (hi : i ≤ 1) (hk : k ≤ 1) :
    line (pp i k) ∉ resSumset (family 0 Q) 3 := by
  have h : fourRows (pp i k) := ⟨i,k,hi,hk,rfl⟩
  exact (row_failure (g:=comb) (D:=fourRows) (b:=1) (by decide) (by decide)
    (inside _ h)).mpr h

theorem missing : ∀ i < 5, Eight.x i ∉ resSumset (family 0 Q) 3 := by
  rintro (_|_|_|_|_|i) hi
  · exact noTwo
  · exact noRow 0 0 (by decide) (by decide)
  · exact noRow 0 1 (by decide) (by decide)
  · exact noRow 1 0 (by decide) (by decide)
  · exact noRow 1 1 (by decide) (by decide)
  · omega

theorem exclude : ¬ tetrahedron (family 0 Q) 3 Eight.x 8 :=
  Eight.exclude missing

/-- Every shorter prefix is a counterexample at its own length. -/
theorem exclude_le {m : ℕ} (hm : m ≤ 8) :
    ¬ tetrahedron (family 0 Q) 3 Eight.x m := by
  have enlarge {a b : ℕ} (e : edge Eight.x m a b) : edge Eight.x 8 a b := by
    obtain ⟨i,j,ij,jm,eq⟩ := e
    exact ⟨i,j,ij,jm.trans_le hm,eq⟩
  rintro ⟨a,b,c,d,ab,bc,cd,va,vb,vc,vd,eab,eac,ebc,ead,ebd,ecd⟩
  exact exclude ⟨a,b,c,d,ab,bc,cd,va,vb,vc,vd,
    enlarge eab,enlarge eac,enlarge ebc,enlarge ead,enlarge ebd,enlarge ecd⟩

theorem admissible : Admissible comb 0 1 Q :=
  extension (g:=comb) (b:=1) (by decide) (by decide) inside shares

end Sharp

/-- At scalar bound zero, every label count below nine fails for an
explicit positive example. The network has arbitrarily late clear cells. -/
theorem sharp :
    Layout comb 0 1 (fun _ => False) Sharp.Q ∧ rate (family 0 Sharp.Q) 0 ∧
    basisOrder (family 0 Sharp.Q) = 3 ∧ restrictedOrder (family 0 Sharp.Q) = 3 ∧
    StrictMono Eight.x ∧ (∀ i < 8, collision (family 0 Sharp.Q) 3 (Eight.x i)) ∧
    (∀ m ≤ 8, ¬ tetrahedron (family 0 Sharp.Q) 3 Eight.x m) := by
  have layout := asLayout Sharp.admissible (by decide)
  have light := sparse layout comb_clear (K:=0) (by simp)
  exact ⟨layout,light,(decision layout comb_clear).1,positive layout light,Eight.strict,
    fun i _ => Sharp.collisions i,fun _ hm => Sharp.exclude_le hm⟩

end Erdos338.Four.Pair.Shift
