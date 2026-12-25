import StencilCriterion
import StencilDense
import ScaleInput

/-! Exact matches on the scale triples. The bound is uniform in the number of rows. -/
set_option autoImplicit false
namespace Erdos338.Overlap.Stencil
open Finset

open Erdos338.Overlap.Scales

variable {A : Set ℕ} {d : ℕ → ℕ} {k : ℕ} {I J B : Finset ℕ}
    {G T : Finset (Finset ℕ)} {Y : ℕ → Multiset ℕ} {φ : Finset ℕ → Finset ℕ}

theorem scale_strong (inc : StrictMono d) (k : ℕ) : Strong (weight d) k := by
  intro a b c e _ _ _ _ eq
  let V := (a ∪ b) ∪ (c ∪ e)
  have sa : a ⊆ V := fun _ h => mem_union_left _ (mem_union_left _ h)
  have sb : b ⊆ V := fun _ h => mem_union_left _ (mem_union_right _ h)
  have sc : c ⊆ V := fun _ h => mem_union_right _ (mem_union_left _ h)
  have se : e ⊆ V := fun _ h => mem_union_right _ (mem_union_right _ h)
  exact digit_identity inc sa sb sc se (by unfold weight at eq; rw [eq])

theorem clean_gap {r : ℕ} {S : Multiset ℕ} (ok : Aligned A) (power : 4^r ∈ A)
    (a : ∀ u ∈ S, u ∈ A) (nd : S.Nodup) (sz : S.card ≤ 4) :
    3*4^r ≠ S.sum := by
  intro h
  have := residue_floor ok power a nd sz (by rw [h])
  have := Nat.pow_pos (n:=r) (by decide : 0 < 4)
  omega

/-- Linear dependence on k for exact group comparisons. The rows
outside B are simple, while the other rows are unrestricted. -/
theorem scale_deficit (ok : Aligned A) (inc : StrictMono d) (power : ∀ i ∈ I, 4^(d i) ∈ A)
    (pos : 0 < k) (hm : width k ≤ J.card)
    (clean : ∀ i ∈ J \ B, (∀ a ∈ Y i, a ∈ A) ∧ (Y i).Nodup ∧ (Y i).card ≤ 4)
    (into : ∀ e ∈ G, φ e ∈ I.powersetCard k)
    (inj : Set.InjOn φ (G : Set (Finset ℕ)))
    (test : ∀ e ∈ G, (∑ i ∈ φ e, weight d i) = ∑ i ∈ e, (Y i).sum) :
    (J \ B).card * (J.powersetCard k).card ≤
      5*k * ((J.powersetCard k) \ G).card * J.card := by
  have R : Patch G k (weight d) (fun i => (Y i).sum) φ :=
    ⟨scale_strong inc k,fun e h => (mem_powersetCard.mp (into e h)).2,test,inj⟩
  apply missing_fraction pos hm R sdiff_subset
  intro i p e h u q
  obtain ⟨a,n,s⟩ := clean i p
  exact clean_gap ok (power u ((mem_powersetCard.mp (into e h)).1 q)) a n s

/-- The selected pattern already fails on a single infinite input.
No information about the restricted order enters this argument. -/
theorem scale_pattern (ok : Aligned A) (inc : StrictMono d) (power : ∀ i, 4^(d i) ∈ A)
    (test : Detects k T) : ¬ infinite_test A 4 k T := by
  intro h
  have f : Flower A 4 0 (triples d) Set.univ := by
    refine ⟨by simp,?_,by simp [triples],by simp [triples],by simp,?_⟩
    · intro i _ a p
      have l := triple_flower (I:={i}) inc (fun j _ => power j)
      exact l.petals i (mem_singleton_self _) a p
    intro i _ j _ ne a p
    have l := triple_flower (I:={i,j}) inc (fun u _ => power u)
    exact l.separate i (mem_insert_self _ _) j (mem_insert_of_mem (mem_singleton_self _)) ne a p
  obtain ⟨Y,ψ,m⟩ := h _ _ f (triple_active A d)
  have R : Patch T k (weight d) (fun i => (Y i).sum) ψ :=
    ⟨scale_strong inc k,m.size,fun e p => by simpa only [triple_weight] using m.sums e p,m.inj⟩
  obtain ⟨_,_,u,_,eq⟩ := test R
  obtain ⟨a,s⟩ := m.rows 0 (mem_range.mpr (by unfold width; omega))
  exact clean_gap ok (power u) a m.marked s eq

theorem aligned_pattern (ok : Aligned A) (ho : HasOrder A 4) (test : Detects k T) :
    ¬ infinite_test A 4 k T := by
  obtain ⟨_,_,inc,power,_⟩ := ladder ok ho
  exact scale_pattern ok inc power test

theorem square_pattern (test : Detects k T) :
    ¬ infinite_test {a : ℕ | ∃ n : ℕ, 0 < n ∧ a = n^2} 4 k T := by
  refine scale_pattern (d:=id) (square_aligned ?_) strictMono_id ?_ test
  · rintro a ⟨n,_,h⟩
    exact ⟨n,h⟩
  intro i
  refine ⟨2^i,Nat.pow_pos (by decide),?_⟩
  change 4^i = _
  rw [← Nat.pow_mul,Nat.mul_comm i,Nat.pow_mul]

end Erdos338.Overlap.Stencil
