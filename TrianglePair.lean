import Mathlib.Tactic.Ring
import ShortDisplay
import ScaleAlphabet

namespace Erdos338.Overlap
open Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {A : Set ℕ} {h k : ℕ} {R : Multiset ℕ} {P Y : ℕ → Multiset ℕ}
    {I J : Finset ℕ}

/-- The nonnegative triangular numbers. Zero can always be discarded. -/
def triangles : Set ℕ := {a | ∃ u : ℕ, 8*a + 1 = u^2}

def squareTriple (m : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < x ∧ x < y ∧ y < z ∧ m = x^2 + y^2 + z^2

/-- External mathematical input. This pairwise consequence of
F. Halter-Koch, Acta Arithmetica 42 (1982), p.13, Corollary 1(c)
leaves the possible exception unlocated. -/
def halterKochPair : Prop :=
  ∀ m n : ℕ, 627 < m → 627 < n → m % 8 = 3 → n % 8 = 3 → m ≠ n →
    squareTriple m ∨ squareTriple n

theorem triangles_iff (a : ℕ) :
    a ∈ triangles ↔ ∃ r : ℕ, 2*a = r*(r+1) := by
  constructor
  · rintro ⟨u,h⟩
    have d : u^2 % 2 = 1 := by omega
    rw [Nat.pow_mod] at d
    have e : u = 2*(u/2)+1 := by
      by_cases v : u%2 = 0
      · rw [v] at d
        contradiction
      omega
    refine ⟨u/2,?_⟩
    have elem : u^2 = 4*((u/2)*(u/2+1))+1 := by
      conv => lhs; rw [e]
      ring
    omega
  rintro ⟨r,h⟩
  refine ⟨2*r+1,?_⟩
  have d : (2*r+1)^2 = 4*(r*(r+1))+1 := by ring
  omega

theorem triple_lift (inc : triangles ⊆ A) (m : ℕ)
    (t : squareTriple (8*m+3)) : liftable A 3 m := by
  obtain ⟨x,y,z,_,xy,yz,eq⟩ := t
  have ex := Scales.square_residue x
  have ey := Scales.square_residue y
  have ez := Scales.square_residue z
  have x1 : x^2 % 8 = 1 := by omega
  have y1 : y^2 % 8 = 1 := by omega
  have z1 : z^2 % 8 = 1 := by omega
  let a := x^2/8
  let b := y^2/8
  let c := z^2/8
  have ax : 8*a + 1 = x^2 := by omega
  have by' : 8*b + 1 = y^2 := by omega
  have cz : 8*c + 1 = z^2 := by omega
  have p : x^2 < y^2 := Nat.pow_lt_pow_left xy (by decide)
  have q : y^2 < z^2 := Nat.pow_lt_pow_left yz (by decide)
  have ab : a ≠ b := by omega
  have ac : a ≠ c := by omega
  have bc : b ≠ c := by omega
  have f : a ∉ ({b,c} : Finset ℕ) := by simp [ab,ac]
  have g : b ∉ ({c} : Finset ℕ) := by simp [bc]
  refine ⟨{a,b,c},?_,?_,?_⟩
  · intro j hj
    simp only [mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl|rfl
    · exact inc ⟨x,ax⟩
    · exact inc ⟨y,by'⟩
    exact inc ⟨z,cz⟩
  · rw [card_insert_of_notMem f,card_insert_of_notMem g,card_singleton]
  rw [sum_insert f,sum_insert g,sum_singleton]
  omega

def positiveTriangles : Set ℕ := {a | a ∈ triangles ∧ 0 < a}

theorem omit_zero (inc : positiveTriangles ⊆ A) {m : ℕ} (u : liftable triangles 3 m) :
    liftable A 3 m := by
  obtain ⟨S,mem,size,wt⟩ := u
  refine ⟨S.erase 0,?_,card_erase_le.trans size,?_⟩
  · intro j hj
    obtain ⟨ne,p⟩ := mem_erase.mp hj
    exact inc ⟨mem j p, Nat.pos_of_ne_zero ne⟩
  exact (sum_erase S (f:=fun x => x) rfl).trans wt

theorem two_lifts (hk : halterKochPair) (inc : positiveTriangles ⊆ A)
    {m n : ℕ} (hm : 79 ≤ m) (hn : 79 ≤ n) (ne : m ≠ n) :
    liftable A 3 m ∨ liftable A 3 n :=
  (hk (8*m+3) (8*n+3) (by omega) (by omega) (by omega) (by omega) (by omega)).imp
    (fun e => omit_zero inc (triple_lift (Set.Subset.refl _) _ e))
    (fun e => omit_zero inc (triple_lift (Set.Subset.refl _) _ e))

end
end Erdos338.Overlap
