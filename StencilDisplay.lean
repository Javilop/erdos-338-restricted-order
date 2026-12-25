import StencilTest
import OrderCriterion

/-! Only one output row, fixed before the input is given, needs to be simple. -/
set_option autoImplicit false
namespace Erdos338.Overlap.Stencil
open Finset

variable {A : Set ℕ} {h k : ℕ} {T : Finset (Finset ℕ)}
    {R : Multiset ℕ} {P Y : ℕ → Multiset ℕ} {I J : Finset ℕ}
    {φ : Finset ℕ → Finset ℕ}

/-- A certificate uses exactly the group positions in T. No matching
of individual rows is part of the certificate. -/
structure Display (A : Set ℕ) (h k : ℕ) (T : Finset (Finset ℕ))
    (R : Multiset ℕ) (P : ℕ → Multiset ℕ) (I : Set ℕ)
    (Y : ℕ → Multiset ℕ) (φ : Finset ℕ → Finset ℕ) : Prop where
  rows : ∀ i ∈ range (width k), (∀ a ∈ Y i, a ∈ A) ∧ (Y i).card ≤ h
  marked : (Y 0).Nodup
  size : ∀ e ∈ T, (φ e).card = k
  inside : ∀ e ∈ T, ∀ i ∈ φ e, i ∈ I
  inj : Set.InjOn φ (T : Set (Finset ℕ))
  high : ∀ e ∈ T, surplus k R P Y (φ e) e
  sums : ∀ e ∈ T, (∑ i ∈ φ e, mass R P i) = ∑ j ∈ e, (Y j).sum

def finite_test (A : Set ℕ) (h k : ℕ) (T : Finset (Finset ℕ)) : Prop :=
  ∃ N : ℕ, ∀ (I : Finset ℕ), N ≤ I.card →
    ∀ R P, Flower A h R P (I : Set ℕ) →
    (∀ i ∈ I, active A h R (P i)) →
    ∃ Y φ, Display A h k T R P I Y φ

/-- A weaker-looking formulation has no numerical threshold at all. -/
def infinite_test (A : Set ℕ) (h k : ℕ) (T : Finset (Finset ℕ)) : Prop :=
  ∀ R P, Flower A h R P Set.univ →
    (∀ i, active A h R (P i)) →
    ∃ Y φ, Display A h k T R P Set.univ Y φ

theorem finite_to_infinite (ok : finite_test A h k T) : infinite_test A h k T := by
  obtain ⟨N,hs⟩ := ok
  intro R P f a
  obtain ⟨Y,φ,s⟩ := hs (range N) (by simp) R P (f.mono (Set.subset_univ _))
    (fun i _ => a i)
  exact ⟨Y,φ,s.rows,s.marked,s.size,fun _ _ _ _ => Set.mem_univ _,s.inj,s.high,s.sums⟩

theorem slots (bound : width k ≤ J.card) :
    ∃ g : ℕ → ℕ, Set.InjOn g (range (width k)) ∧ ∀ i ∈ range (width k), g i ∈ J := by
  have cmp : Fintype.card ↥(range (width k)) ≤ Fintype.card ↥J := by simpa using bound
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le cmp
  let g (i : ℕ) := if p : i ∈ range (width k) then (e ⟨i,p⟩).val else 0
  have at_i (i : ℕ) (p : i ∈ range (width k)) : g i = (e ⟨i,p⟩).val := dite_eq_left p
  refine ⟨g,?_,?_⟩
  · intro i p j q h
    rw [at_i i p,at_i j q] at h
    exact congrArg Subtype.val (e.injective (Subtype.ext h))
  intro i p
  rw [at_i i p]
  exact (e ⟨i,p⟩).property

theorem present {c : ℕ → Fin h} (sub : T ⊆ (range (width k)).powersetCard k)
    (m : OverlapMatch A h k R P I Y J c (J.powersetCard k) φ)
    (zero : (∑ i ∈ J, offset Y c i) = 0) : ∃ Z ψ, Display A h k T R P I Z ψ := by
  obtain ⟨g,inj,land⟩ := slots m.length
  have within (e : Finset ℕ) (p : e ∈ T) := (mem_powersetCard.mp (sub p)).1
  have hit (e : Finset ℕ) (p : e ∈ T) : e.image g ∈ J.powersetCard k := by
    refine mem_powersetCard.mpr ⟨image_subset_iff.mpr (fun i q => land i (within e p q)),?_⟩
    rw [card_image_of_injOn (inj.mono (coe_subset.mpr (within e p)))]
    exact (mem_powersetCard.mp (sub p)).2
  have first : 0 ∈ range (width k) := mem_range.mpr (by unfold width; omega)
  refine ⟨Y ∘ g,fun e => φ (e.image g),fun i p => m.output _ (land i p),?_,
    fun e p => (mem_powersetCard.mp (m.into _ (hit e p))).2,
    fun e p _ q => (mem_powersetCard.mp (m.into _ (hit e p))).1 q,?_,?_,?_⟩
  · exact clean_word (c:=c) ((sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp
      zero _ (land _ first))
  · intro a p b q h
    have eq := m.injective (hit a p) (hit b q) h
    ext i
    constructor
    · intro r
      obtain ⟨j,s,e⟩ := mem_image.mp (eq ▸ (mem_image_of_mem g r) : g i ∈ b.image g)
      exact (inj (within b q s) (within a p r) e) ▸ s
    intro r
    obtain ⟨j,s,e⟩ := mem_image.mp (eq.symm ▸ (mem_image_of_mem g r) : g i ∈ a.image g)
    exact (inj (within a p s) (within b q r) e) ▸ s
  · intro e p
    obtain ⟨D,s,b⟩ := m.high _ (hit e p)
    refine ⟨D,s,fun a q => ?_⟩
    have le := b a q
    rw [sum_image (inj.mono (coe_subset.mpr (within e p)))] at le
    exact le
  intro e p
  rw [m.sums _ (hit e p),sum_image (inj.mono (coe_subset.mpr (within e p)))]
  rfl

theorem perfect_test (sub : T ⊆ (range (width k)).powersetCard k) (p : perfect A h k) :
    finite_test A h k T := by
  obtain ⟨N,hs⟩ := p
  refine ⟨N,?_⟩
  intro I b R P f a
  obtain ⟨_,_,_,_,m,zero⟩ := hs I b R P f a
  exact present sub m zero

end Erdos338.Overlap.Stencil
