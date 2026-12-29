import PairPositive
import PairPowers

/-!
The primary columns can both fail at infinitely many indices while
every total from three onwards is a vertex. The shadow is precisely
the pair sums across the two colors. In particular it contains
arbitrarily high translates of an entire infinite color class.
-/

set_option autoImplicit false
namespace Erdos338.Four.Pair.Noise

/-- Different indices are at distance at least three. -/
structure Spaced (P : ℕ → Prop) : Prop where
  low : ∀ n, P n → 4 ≤ n
  apart : ∀ n m, P n → P m → n ≤ m+2 → m ≤ n+2 → n=m

/-- Use the three extra tag indices 0,1,2. -/
def tags (t : ℕ) : Prop := t ≤ 2

/-- A false index supplies its shift by two, a true index its shift by four. -/
def slots (P : ℕ → Prop) (c : ℕ → Bool) (v : ℕ) : Prop :=
  ∃ n, P n ∧ n = v + (if c n then 4 else 2)

def bit (b : Bool) : ℕ := if b then 1 else 0

variable {P : ℕ → Prop}

/-- At a primary omission the smaller tag index is uniquely prescribed.
No slot arising from a different index can interfere. -/
theorem word_iff (hp : Spaced P) (c : ℕ → Bool) {n t : ℕ} (hn : P n) :
    Word tags (slots P c) n t ↔ t = bit (c n) := by
  constructor
  · rintro ⟨u,v,ht,hu,tu,⟨m,hm,slot⟩,eq⟩
    unfold tags at ht hu
    have same := hp.apart m n hm hn (by split at slot <;> omega)
      (by split at slot <;> omega)
    subst m
    unfold bit
    by_cases h : c n = true
    · rw [ite_eq_left h] at slot ⊢
      omega
    · rw [ite_eq_right h] at slot ⊢
      omega
  · rintro rfl
    have hi := hp.low n hn
    unfold bit
    by_cases h : c n = true
    · rw [ite_eq_left h]
      refine ⟨2,n-4,by unfold tags; decide,by unfold tags; decide,by decide,⟨n,hn,?_⟩,by omega⟩
      rw [ite_eq_left h]
      omega
    · rw [ite_eq_right h]
      refine ⟨1,n-2,by unfold tags; decide,by unfold tags; decide,by decide,⟨n,hn,?_⟩,by omega⟩
      rw [ite_eq_right h]
      omega

/-- All indices are repaired irrespective of the coloring. -/
theorem vertices (hp : Spaced P) (c : ℕ → Bool) (n : ℕ) (hn : 3 ≤ n) :
    n ∈ resSumset (basis P P tags (slots P c)) 3 := by
  rcases rows P P tags (slots P c) n hn with done | ⟨i,hi,rfl⟩
  · exact done
  by_cases pi : P i
  · exact wordRow ((word_iff hp c pi).mpr rfl)
  · exact primary hi (Or.inl pi)

private theorem bits {a b : Bool} (eq : bit a % 2 = bit b % 2) : a = b := by
  revert eq
  cases a <;> cases b <;> decide

/-- The parity comparison in joint discards exactly the same-color pairs. -/
theorem shadow_iff (hp : Spaced P) (b4 : B4 P) (c : ℕ → Bool) (s : ℕ) :
    shadow P P tags (slots P c) s ↔
      ∃ x y, P x ∧ P y ∧ c x ≠ c y ∧ x+y=s := by
  constructor
  · rintro ⟨⟨x,y,hx,hy,ne,eq⟩,_,no⟩
    refine ⟨x,y,hx,hy,?_,eq⟩
    intro same
    exact no ⟨x,y,bit (c x),bit (c y),hx,hy,ne,eq,
      (word_iff hp c hx).mpr rfl,(word_iff hp c hy).mpr rfl,by rw [same]⟩
  · rintro ⟨x,y,hx,hy,diff,rfl⟩
    have pair : pairs P (x+y) := ⟨x,y,hx,hy,fun eq => diff (congrArg c eq),rfl⟩
    refine ⟨pair,pair,?_⟩
    rintro ⟨a,b,t,r,pa,pb,_,eq,wa,wb,par⟩
    rw [(word_iff hp c pa).mp wa,(word_iff hp c pb).mp wb] at par
    have same := bits par
    rcases uniquePair b4 pa pb hx hy eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact diff same
    · exact diff same.symm

theorem powers_spaced : Spaced powers := by
  constructor
  · rintro _ ⟨i,rfl⟩
    have h : 32^1 ≤ 32^(i+1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact (show 4 ≤ 32^1 by decide).trans h
  · rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩ h g
    rw [Nat.pow_succ,Nat.pow_succ] at h g ⊢
    omega

/-- The positive powers of 32 alternate between residues two and one. -/
def phase (n : ℕ) : Bool := decide (n%3=1)

private theorem evenResidue (i : ℕ) : 32^(2*i)%3=1 := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [show 2*(i+1)=2*i+2 by omega,Nat.pow_add,Nat.mul_mod,ih]

theorem bothColors (b : Bool) (N : ℕ) :
    ∃ n, N < n ∧ powers n ∧ phase n = b := by
  cases b with
  | false =>
    refine ⟨32^(2*N+1),?_,⟨2*N,rfl⟩,?_⟩
    · exact lt_trans (show N < 2*N+1 by omega) (Nat.lt_pow_self (by decide))
    · unfold phase
      rw [Nat.pow_succ,Nat.mul_mod,evenResidue]
      decide
  | true =>
    refine ⟨32^(2*(N+1)),?_,⟨2*N+1,?_⟩,?_⟩
    · exact lt_trans (show N < 2*(N+1) by omega) (Nat.lt_pow_self (by decide))
    · rw [show 2*(N+1)=2*N+1+1 by omega]
    · unfold phase
      rw [evenResidue]
      decide

theorem allVertices (n : ℕ) (hn : 3 ≤ n) :
    n ∈ resSumset (basis powers powers tags (slots powers phase)) 3 :=
  vertices powers_spaced phase n hn

/-- One high translate works simultaneously for the entire opposite color class. -/
theorem translates (b : Bool) (M : ℕ) :
    ∃ z, M < z ∧ powers z ∧ phase z ≠ b ∧
      ∀ x, powers x → phase x = b → shadow powers powers tags (slots powers phase) (z+x) := by
  obtain ⟨z,mz,pz,cz⟩ := bothColors (!b) M
  have ne : phase z ≠ b := by rw [cz]; cases b <;> decide
  refine ⟨z,mz,pz,ne,?_⟩
  intro x px cx
  exact (shadow_iff powers_spaced powers_b4 phase _).mpr
    ⟨z,x,pz,px,by rw [cx]; exact ne,rfl⟩

/-- Use 32 and 32³ as two fixed anchors of the same color. -/
theorem repeatedDifference :
    ∀ M : ℕ, ∃ u, M < u ∧ shadow powers powers tags (slots powers phase) u ∧
      shadow powers powers tags (slots powers phase) (u+32736) := by
  intro M
  obtain ⟨z,mz,_,_,tr⟩ := translates false M
  refine ⟨z+32,by omega,tr 32 ⟨0,rfl⟩ (by decide),?_⟩
  rw [show z+32+32736=z+32768 by omega]
  exact tr 32768 ⟨2,rfl⟩ (by decide)

/-- If the links between columns are discarded, a single fixed
difference permits even one infinite sequence with the required growth. -/
theorem unlinked :
    ∃ u : ℕ → ℕ,
      (∀ i, shadow powers powers tags (slots powers phase) (u i) ∧
        shadow powers powers tags (slots powers phase) (u i+32736)) ∧
      ∀ i j, i < j → 2 * u i < u j := by
  let f := fun M => (repeatedDifference M).choose
  have pick (M : ℕ) : M < f M ∧ shadow powers powers tags (slots powers phase) (f M) ∧
      shadow powers powers tags (slots powers phase) (f M+32736) :=
    (repeatedDifference M).choose_spec
  let u : ℕ → ℕ := Nat.rec (f 0) (fun _ x => f (2*x))
  have step (i : ℕ) : 2 * u i < u (i+1) := (pick (2*u i)).1
  have inc : StrictMono u := strictMono_nat_of_lt_succ (fun i => by have := step i; omega)
  refine ⟨u,?_,?_⟩
  · intro i
    cases i with
    | zero => exact (pick 0).2
    | succ i => exact (pick (2*u i)).2
  · intro i j ij
    exact (step i).trans_le (inc.monotone ij)

private theorem powerResidues {n : ℕ} (hn : powers n) : n%3=1 ∨ n%3=2 := by
  have residues (j : ℕ) : 32^j%3=1 ∨ 32^j%3=2 := by
    induction j with
    | zero => decide
    | succ j ih =>
      rw [Nat.pow_succ,Nat.mul_mod]
      rcases ih with h | h <;> rw [h] <;> decide
  obtain ⟨i,rfl⟩ := hn
  exact residues (i+1)

private theorem shadowResidue {s : ℕ}
    (hs : shadow powers powers tags (slots powers phase) s) : s%3=0 := by
  obtain ⟨x,y,hx,hy,diff,rfl⟩ := (shadow_iff powers_spaced powers_b4 phase s).mp hs
  have rx := powerResidues hx
  have ry := powerResidues hy
  by_contra fail
  have same : x%3=y%3 := by omega
  apply diff
  unfold phase
  rw [same]

/-- With the links, even a run of length four is impossible. -/
theorem noRunFour : ¬ Run (shadow powers powers tags (slots powers phase)) 4 := by
  rintro ⟨w,d,u,hw,hd,cols,grow,links⟩
  obtain ⟨p,eq,rest⟩ := align powers_b4
    (D := shadow powers powers tags (slots powers phase))
    (fun _ h => h.1) (by decide : 4 ≤ 4) hw hd cols grow links
  obtain ⟨le,ps⟩ := rest 0 (by decide)
  have rem := powerResidues ps
  have a := shadowResidue hw
  have b := shadowResidue (cols 0 (by decide)).1
  have c := shadowResidue (cols 0 (by decide)).2
  omega

end Erdos338.Four.Pair.Noise
