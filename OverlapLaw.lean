import JointSlots
import DenseOverlap

namespace Erdos338.Overlap
open Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {A : Set ℕ} {h k : ℕ} {R : Multiset ℕ} {P Y : ℕ → Multiset ℕ}
    {I J : Finset ℕ}

/-! Compare only groups of k rows. A support of size k survives even
    after cancellation and division by a common factor. -/

def offset (Y : ℕ → Multiset ℕ) (c : ℕ → Fin h) (i : ℕ) :=
  (Y i).card - ((Y i).toFinset.image c).card

def surplus (k : ℕ) (R : Multiset ℕ) (P Y : ℕ → Multiset ℕ)
    (u v : Finset ℕ) : Prop :=
  ∃ D : Finset ℕ, k ≤ D.card ∧ ∀ a ∈ D,
    (∑ i ∈ v, (Y i).count a) < ∑ j ∈ u, (R+P j).count a

/-- No ordering of the rows is fixed between the two systems. -/
structure OverlapMatch (A : Set ℕ) (h k : ℕ)
    (R : Multiset ℕ) (P : ℕ → Multiset ℕ) (I : Finset ℕ)
    (Y : ℕ → Multiset ℕ) (J : Finset ℕ) (c : ℕ → Fin h)
    (G : Finset (Finset ℕ)) (φ : Finset ℕ → Finset ℕ) : Prop where
  length : width k ≤ J.card
  fraction : I.card ≤ 2 * (J.card * expense h)
  output : ∀ i ∈ J, (∀ a ∈ Y i, a ∈ A) ∧ (Y i).card ≤ h
  budget : 2 * (∑ i ∈ J, offset Y c i) ≤ J.card
  sub : G ⊆ J.powersetCard k
  dense : factor k * ((J.powersetCard k) \ G).card < (J.powersetCard k).card
  into : ∀ e ∈ G, φ e ∈ I.powersetCard k
  injective : Set.InjOn φ (G : Set (Finset ℕ))
  high : ∀ e ∈ G, surplus k R P Y (φ e) e
  sums : ∀ e ∈ G, (∑ i ∈ φ e, mass R P i) = ∑ j ∈ e, (Y j).sum

def reaches (A : Set ℕ) (h k : ℕ) : Prop :=
  ∃ N : ℕ, ∀ (I : Finset ℕ), N ≤ I.card →
    ∀ R P, Flower A h R P (I : Set ℕ) →
    (∀ i ∈ I, active A h R (P i)) →
    ∃ Y J c G φ, OverlapMatch A h k R P I Y J c G φ

def perfect (A : Set ℕ) (h k : ℕ) : Prop :=
  ∃ N : ℕ, ∀ (I : Finset ℕ), N ≤ I.card →
    ∀ R P, Flower A h R P (I : Set ℕ) →
    (∀ i ∈ I, active A h R (P i)) →
    ∃ Y J c φ, OverlapMatch A h k R P I Y J c (J.powersetCard k) φ ∧
      (∑ i ∈ J, offset Y c i) = 0

theorem perfect_reaches (good : perfect A h k) : reaches A h k := by
  obtain ⟨N,hn⟩ := good
  refine ⟨N,?_⟩
  intro I hi R P hp ha
  obtain ⟨Y,J,c,φ,m,_⟩ := hn I hi R P hp ha
  exact ⟨Y,J,c,_,φ,m⟩

end
end Erdos338.Overlap
