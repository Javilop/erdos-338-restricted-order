module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.Choose

@[expose] public section

/-! Label propagation across exchanges of one or two points. -/
set_option autoImplicit false
namespace Erdos338.Overlap
open Finset

variable {ι κ : Type*} [DecidableEq ι]
  {m E : Finset ι} {k : ℕ} {x : κ → ℕ} {t : ι → ℕ} {φ : Finset ι → Finset κ}
  {i j z w : ι}

/-- Data for a matching of every k-subset of m to a k-subset of labels. -/
structure FullMatch (m : Finset ι) (k : ℕ) (x : κ → ℕ) (t : ι → ℕ)
    (φ : Finset ι → Finset κ) : Prop where
  sid : ∀ a b c d : Finset κ, a.card = k → b.card = k → c.card = k → d.card = k →
    (∑ i ∈ a, x i) + (∑ i ∈ b, x i) = (∑ i ∈ c, x i) + (∑ i ∈ d, x i) →
    a.val + b.val = c.val + d.val
  size : ∀ e ∈ m.powersetCard k, (φ e).card = k
  wt : ∀ e ∈ m.powersetCard k, (∑ i ∈ φ e, x i) = ∑ j ∈ e, t j
  inj : Set.InjOn φ (m.powersetCard k : Set (Finset ι))

def replaceAt (E : Finset ι) (i z : ι) := insert z (E.erase i)

theorem replaceAt_mem (e : E ∈ m.powersetCard k) (p : i ∈ E) (q : z ∈ m \ E) :
    replaceAt E i z ∈ m.powersetCard k := by
  obtain ⟨sub, sz⟩ := mem_powersetCard.mp e
  obtain ⟨inside, out⟩ := mem_sdiff.mp q
  refine mem_powersetCard.mpr ⟨insert_subset inside ((erase_subset _ _).trans sub), ?_⟩
  have pos := card_pos.mpr (show E.Nonempty from ⟨i,p⟩)
  rw [replaceAt, card_insert_of_notMem (fun h => out (mem_of_mem_erase h)),
    card_erase_of_mem p]
  omega

theorem replaceAt_sum (t : ι → ℕ) (p : i ∈ E) (q : z ∉ E) :
    (∑ j ∈ replaceAt E i z, t j) + t i = (∑ j ∈ E, t j) + t z := by
  rw [replaceAt, sum_insert (fun h => q (mem_of_mem_erase h))]
  have := sum_erase_add E t p
  omega

namespace FullMatch

variable (R : FullMatch m k x t φ)
include R

omit [DecidableEq ι] in
/-- A numerical parallelogram forces membership in at least one of the opposite labels. -/
theorem propagate {A B C D : Finset ι}
    (a : A ∈ m.powersetCard k) (b : B ∈ m.powersetCard k)
    (c : C ∈ m.powersetCard k) (d : D ∈ m.powersetCard k)
    (h : (∑ i ∈ A, t i) + (∑ i ∈ B, t i) = (∑ i ∈ C, t i) + (∑ i ∈ D, t i))
    {u : κ} (s : u ∈ φ A) (l : u ∉ φ C) : u ∈ φ D := by
  have eq := R.sid _ _ _ _ (R.size A a) (R.size B b) (R.size C c) (R.size D d)
    (by rwa [R.wt A a, R.wt B b, R.wt C c, R.wt D d])
  have v : u ∈ (φ A).val + (φ B).val := Multiset.mem_add.mpr (.inl s)
  rw [eq, Multiset.mem_add] at v
  exact v.resolve_left l

omit [DecidableEq ι] in
theorem distinguishes {A B : Finset ι} (a : A ∈ m.powersetCard k)
    (b : B ∈ m.powersetCard k) (d : A ≠ B) : ∃ u ∈ φ A, u ∉ φ B :=
  not_subset.mp fun sub => d (R.inj a b
    (eq_of_subset_of_card_le sub ((R.size B b).trans (R.size A a).symm).le))

theorem loss (e : E ∈ m.powersetCard k) (p : i ∈ E) (q : z ∈ m \ E) :
    ∃ u ∈ φ E, u ∉ φ (replaceAt E i z) := by
  apply R.distinguishes e (replaceAt_mem e p q)
  intro h
  exact (mem_sdiff.mp q).2 (h.symm ▸ (mem_insert_self z (E.erase i)))

/-- Losses in different rows and different columns cannot coincide. -/
theorem crosses (e : E ∈ m.powersetCard k) (p : i ∈ E) (p' : j ∈ E)
    (q : z ∈ m \ E) (q' : w ∈ m \ E) (ij : i ≠ j) (zw : z ≠ w)
    {u : κ} (s : u ∈ φ E) (l : u ∉ φ (replaceAt E i z)) : u ∈ φ (replaceAt E j w) := by
  have a := replaceAt_mem e p q
  have b := replaceAt_mem e p' q'
  have r : j ∈ replaceAt E i z := mem_insert_of_mem (mem_erase.mpr ⟨ij.symm,p'⟩)
  have f : w ∉ replaceAt E i z := fun h =>
    (mem_sdiff.mp q').2 (mem_of_mem_erase ((mem_insert.mp h).resolve_left zw.symm))
  have g : w ∈ m \ replaceAt E i z := mem_sdiff.mpr ⟨(mem_sdiff.mp q').1,f⟩
  refine R.propagate e (replaceAt_mem a r g) a b ?_ s l
  have := replaceAt_sum t p (mem_sdiff.mp q).2
  have := replaceAt_sum t p' (mem_sdiff.mp q').2
  have := replaceAt_sum t r f
  omega

/-- One label occurs in every exchange that inserts z, regardless of the point removed. -/
theorem common (e : E ∈ m.powersetCard k) (p : i ∈ E)
    (q : z ∈ m \ E) (q' : w ∈ m \ E) (zw : z ≠ w) :
    ∃ u, ∀ j ∈ E, u ∈ φ (replaceAt E j z) := by
  have a := replaceAt_mem e p q
  have b := replaceAt_mem e p q'
  have n : replaceAt E i z ≠ replaceAt E i w := by
    intro h
    have r : z ∈ replaceAt E i w := h ▸ (mem_insert_self z (E.erase i))
    exact (mem_sdiff.mp q).2 (mem_of_mem_erase ((mem_insert.mp r).resolve_left zw))
  obtain ⟨u,s,l⟩ := R.distinguishes a b n
  refine ⟨u, fun j r => R.propagate a (replaceAt_mem e r q') b (replaceAt_mem e r q) ?_ s l⟩
  have := replaceAt_sum t p (mem_sdiff.mp q).2
  have := replaceAt_sum t p (mem_sdiff.mp q').2
  have := replaceAt_sum t r (mem_sdiff.mp q).2
  have := replaceAt_sum t r (mem_sdiff.mp q').2
  omega

end FullMatch
end Erdos338.Overlap
