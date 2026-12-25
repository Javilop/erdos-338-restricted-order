module

public import Erdos338.Defs
public import Rigidity

@[expose] public section

/-! Input rows with a fixed multiset root and disjoint nonempty petals. -/
set_option autoImplicit false
namespace Erdos338.Overlap
open Finset

structure Flower (A : Set ℕ) (h : ℕ) (R : Multiset ℕ) (P : ℕ → Multiset ℕ)
    (I : Set ℕ) : Prop where
  root : ∀ a ∈ R, a ∈ A ∧ 0 < a
  petals : ∀ i ∈ I, ∀ a ∈ P i, a ∈ A ∧ 0 < a
  size : ∀ i ∈ I, R.card + (P i).card ≤ h
  nonempty : ∀ i ∈ I, 0 < (P i).card
  outside : ∀ i ∈ I, ∀ a ∈ P i, a ∉ R
  separate : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ a ∈ P i, a ∉ P j

def mass (R : Multiset ℕ) (P : ℕ → Multiset ℕ) (i : ℕ) := (R + P i).sum

def Strong (x : ℕ → ℕ) (k : ℕ) : Prop :=
  ∀ a b c d : Finset ℕ, a.card = k → b.card = k → c.card = k → d.card = k →
    (∑ i ∈ a, x i) + (∑ i ∈ b, x i) = (∑ i ∈ c, x i) + (∑ i ∈ d, x i) →
    a.val + b.val = c.val + d.val

end Erdos338.Overlap
