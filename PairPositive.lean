import PairGame
import PairAlign
import PairRows

/-!
The forward proof only uses the two-term uniqueness in the first
column and its progression-free restricted pair sums. No inverse
description of which totals are missing is imported.
-/
set_option autoImplicit false
namespace Erdos338.Four.Pair
open scoped Classical
noncomputable section

variable {P Q E W D : ℕ → Prop}

/-- Match two words by the parity of their smaller tags. They need
not use the same tags or the same element of the last column. -/
def joint (P E W : ℕ → Prop) (s : ℕ) : Prop :=
  ∃ x y t r, P x ∧ P y ∧ x ≠ y ∧ x+y=s ∧
    Word E W x t ∧ Word E W y r ∧ t%2=r%2

/-- This set of pair sums can be infinite on either side of the decision. -/
def shadow (P Q E W : ℕ → Prop) (s : ℕ) : Prop :=
  pairs P s ∧ pairs Q s ∧ ¬ joint P E W s

/-- The shift by 22 accounts for subtracting the prefix length 3 from
each of the two totals 120n+14. -/
def scaled (D : ℕ → Prop) (s : ℕ) : Prop := ∃ v, D v ∧ s = 120*v+22

theorem certificate (hp : B4 P) :
    Cert (basis P Q E W) 3 3 (scaled (shadow P Q E W)) := by
  intro a b ab absent
  rcases rows P Q E W (3+a) (by omega) with va|⟨i,hi,ai⟩
  · exact Or.inl va
  rcases rows P Q E W (3+b) (by omega) with vb|⟨j,hj,bj⟩
  · exact Or.inr vb
  rw [ai,bj]
  have ij : i ≠ j := by unfold line at ai bj; omega
  by_cases pi : P i
  case neg => exact Or.inl (primary hi (Or.inl pi))
  by_cases pj : P j
  case neg => exact Or.inr (primary hj (Or.inl pj))
  by_cases qi : Q i
  case neg => exact Or.inl (primary hi (Or.inr qi))
  by_cases qj : Q j
  case neg => exact Or.inr (primary hj (Or.inr qj))
  have link : joint P E W (i+j) := by
    by_contra fail
    exact absent ⟨i+j,⟨⟨i,j,pi,pj,ij,rfl⟩,⟨i,j,qi,qj,ij,rfl⟩,fail⟩,
      by unfold line at ai bj; omega⟩
  obtain ⟨x,y,t,r,px,py,_,e,vx,_,_⟩ := link
  rcases uniquePair hp px py pi pj e with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact Or.inl (wordRow vx)
  · exact Or.inr (wordRow vx)

private theorem free (hp : B4 P) : NoAP (scaled (shadow P Q E W)) := by
  rintro a b c ⟨i,pi,hi⟩ ⟨j,pj,hj⟩ ⟨l,pl,hl⟩ eq
  have := noAP hp i j l pi.1 pj.1 pl.1 (by omega)
  omega

private theorem unscale {k : ℕ} (hk : 0 < k) (run : Run (scaled D) k) : Run D k := by
  obtain ⟨w,d,u,⟨b,hb,w0⟩,hd,cols,grow,links⟩ := run
  let v := fun i => u i / 120
  have scale (i : ℕ) (hi : i < k) : D (v i) ∧ u i = 120*v i+22 := by
    obtain ⟨a,ha,e⟩ := (cols i hi).1
    have ne : v i = a := by unfold v; omega
    rw [ne]
    exact ⟨ha,e⟩
  have d0 : d = 120*(d/120) := by
    obtain ⟨a,_,e⟩ := (cols 0 hk).2
    have := (scale 0 hk).2
    omega
  refine ⟨b,d/120,v,hb,by omega,?_,?_,?_⟩
  · intro i hi
    obtain ⟨a,ha,e⟩ := (cols i hi).2
    obtain ⟨first,s⟩ := scale i hi
    exact ⟨first,(show a=v i+d/120 by omega) ▸ ha⟩
  · intro i j ij jk
    have := grow i j ij jk
    have := (scale i (by omega)).2
    have := (scale j jk).2
    omega
  · intro i j ij jk near
    obtain ⟨z,⟨a,ha,e⟩,link⟩ := links i j ij jk near
    have := (scale i (by omega)).2
    have := (scale j jk).2
    exact ⟨a,ha,by omega⟩

/-- A missing run forces a clique on any challenge, with no restriction
on whether the labels themselves have repeated representations. -/
theorem force (hp : B4 P) {k : ℕ} (hk : 0 < k)
    (stop : ¬ Run (shadow P Q E W) k) {x : ℕ → ℕ} (inc : StrictMono x) :
    tetrahedron (basis P Q E W) 3 x (8*k+9) := by
  rw [show 8*k+9 = 3+8*k+6 by omega]
  exact Game.clique (certificate hp) (free hp) (fun run => stop (unscale hk run)) inc

theorem ordinary (P Q E W : ℕ → Prop) : HasOrder (basis P Q E W) 3 := by
  apply Filter.eventually_atTop.mpr
  refine ⟨3,?_⟩
  intro n hn
  rcases rows P Q E W n hn with ⟨s,sub,c,e⟩|⟨i,_,rfl⟩
  · exact ⟨s.val,fun a ha => sub a ha,c,(Finset.sum_val _).trans e⟩
  have f : 4 ∈ basis P Q E W := Or.inr (Or.inl rfl)
  have col : column P Q W (40*i+2) := by unfold column; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> intros <;> omega
  have mul : 3*(40*i+2) ∈ basis P Q E W :=
    Or.inr (Or.inr (Or.inr (Or.inr ⟨_,col,rfl⟩)))
  refine ⟨{4,4,3*(40*i+2)},?_,?_,?_⟩
  · intro y hy
    simp at hy
    rcases hy with rfl|rfl
    · exact f
    · exact mul
  · simp
  · simp [line]; omega

/-- This implication uses the four-vertex theorem. The file proving
obstructions plays no role in the derivation. -/
theorem coverage (hp : B4 P) {k : ℕ} (hk : 0 < k)
    (stop : ¬Run (shadow P Q E W) k) : HasRestrictedOrder (basis P Q E W) 3 :=
  backward (ordinary P Q E W) ⟨_, fun _ inc _ => force hp hk stop inc⟩

end
end Erdos338.Four.Pair
