import ShiftData

/-!
The endpoints of a cell form an oriented interval. The two outer
translations use endpoint keys. The two inner ones use a private key.
All the sums of different entries of the second column are fixed,
while its individual entries need not be.
-/
set_option autoImplicit false
namespace Erdos338.Four.Pair.Shift

structure Network where
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  lt : ∀ i, lo i < hi i
  cap : ∀ i, hi i ≤ i+1

def Touch (g : Network) (i j : ℕ) : Prop :=
  i = j ∨ g.hi i = g.lo j ∨ g.hi j = g.lo i

def Plus (g : Network) (i t : ℕ) : Prop := t = 2*i+1 ∨ t = 2*g.hi i
def Minus (g : Network) (i t : ℕ) : Prop := t = 2*i+1 ∨ t = 2*g.lo i ∨ t = 0

def Up (g : Network) (N b n : ℕ) : Prop :=
  ∃ i k t, N ≤ i ∧ k ≤ i+1 ∧ Plus g i t ∧ n = pp i k + b*offs t

def Down (g : Network) (N b n : ℕ) : Prop :=
  ∃ i k t, N ≤ i ∧ k ≤ i+1 ∧ Minus g i t ∧ n + b*offs t = pp i k

def core (g : Network) (N b n : ℕ) : Prop :=
  Fill b n ∨ Up g N b n ∨ Down g N b n

structure Admissible (g : Network) (N b : ℕ) (Q : ℕ → Prop) : Prop where
  small : b < 17
  pos : ¬ Q 0
  contains : ∀ n, core g N b n → Q n
  fixed : pairs Q = pairs (core g N b)

/-- A rule on the pair sums only. No hypothesis about an individual
common point of the two columns occurs here. -/
def Filtered (g : Network) (N : ℕ) (Q : ℕ → Prop) : Prop :=
  ∀ i j k l, N ≤ i → N ≤ j → k ≤ i+1 → l ≤ j+1 →
    pairs Q (pp i k + pp j l) → Touch g i j

end Erdos338.Four.Pair.Shift
