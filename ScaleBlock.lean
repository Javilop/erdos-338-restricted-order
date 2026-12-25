import ScaleDigits

/-! Labels of a complete block from modular group comparisons alone. -/
set_option autoImplicit false
namespace Erdos338.Overlap.Scales
open Finset

def weight (d : ℕ → ℕ) (i : ℕ) := 3 * 4^(d i)

def dial (I : Finset ℕ) (d : ℕ → ℕ) := 4 * 4^(I.sup d)

/-- These data contain no row-by-row weight comparisons and no exact group sums. -/
structure ResidueBlock (I m : Finset ℕ) (k : ℕ) (d t : ℕ → ℕ)
    (φ : Finset ℕ → Finset ℕ) : Prop where
  inc : StrictMono d
  into : ∀ e ∈ m.powersetCard k, φ e ∈ I.powersetCard k
  inj : Set.InjOn φ (m.powersetCard k : Set (Finset ℕ))
  test : ∀ e ∈ m.powersetCard k,
    (∑ i ∈ φ e, weight d i) ≡ (∑ i ∈ e, t i) [MOD dial I d]

structure Labelling (E : Finset ℕ) (z : ℕ) (φ : Finset ℕ → Finset ℕ)
    (f : ℕ → ℕ) (u : ℕ) : Prop where
  one : Set.InjOn f E
  base : E.image f = φ E
  fresh : u ∉ φ E
  move : ∀ i ∈ E, insert u ((E.erase i).image f) = φ (replaceAt E i z)

namespace ResidueBlock

variable {I m E : Finset ℕ} {k z : ℕ} {d t : ℕ → ℕ} {φ : Finset ℕ → Finset ℕ}
    (R : ResidueBlock I m k d t φ)
include R

/-- Two numerical sums that agree modulo the dial have the same pair of
label groups as a multiset of labels. -/
theorem corner {A B C D : Finset ℕ}
    (a : A ∈ m.powersetCard k) (b : B ∈ m.powersetCard k)
    (c : C ∈ m.powersetCard k) (e : D ∈ m.powersetCard k)
    (h : (∑ i ∈ A, t i) + (∑ i ∈ B, t i) = (∑ i ∈ C, t i) + (∑ i ∈ D, t i))
    {u : ℕ} (s : u ∈ φ A) (l : u ∉ φ C) : u ∈ φ D := by
  have p := (R.test _ a).add (R.test _ b)
  rw [h] at p
  have sub (L : Finset ℕ) (w : L ∈ m.powersetCard k) : φ L ⊆ I :=
    (mem_powersetCard.mp (R.into L w)).1
  have eq := digit_identity R.inc (sub A a) (sub B b) (sub C c) (sub D e)
    (p.trans ((R.test _ c).add (R.test _ e)).symm)
  have v : u ∈ (φ A).val + (φ B).val := Multiset.mem_add.mpr (.inl s)
  rw [eq, Multiset.mem_add] at v
  exact v.resolve_left l

theorem distinct {A B : Finset ℕ} (a : A ∈ m.powersetCard k)
    (b : B ∈ m.powersetCard k) (h : A ≠ B) : ∃ u ∈ φ A, u ∉ φ B := by
  have size (L : Finset ℕ) (w : L ∈ m.powersetCard k) : (φ L).card = k :=
    (mem_powersetCard.mp (R.into L w)).2
  exact not_subset.mp fun sub => h (R.inj a b
    (eq_of_subset_of_card_le sub ((size B b).trans (size A a).symm).le))

/-- Each of k different auxiliary exchanges hides a different label.
All but the matching one survive insertion of the same extra point z. -/
theorem old_labels (e : E ∈ m.powersetCard k) (q : z ∈ m \ E) (hm : 2*k+1 ≤ m.card) :
    ∃ f : ℕ → ℕ, Set.InjOn f E ∧ E.image f = φ E ∧
      ∀ i ∈ E, (E.erase i).image f ⊆ φ (replaceAt E i z) := by
  obtain ⟨g,inj,out⟩ := alternatives e q hm
  have lose (i : ℕ) (p : i ∈ E) : ∃ u ∈ φ E, u ∉ φ (replaceAt E i (g i)) := by
    refine R.distinct e (replaceAt_mem e p (out i p).1) ?_
    intro h
    exact (mem_sdiff.mp (out i p).1).2 (h.symm ▸ (mem_insert_self _ _))
  choose! f s l using lose
  have survive (i : ℕ) (p : i ∈ E) (j : ℕ) (r : j ∈ E)
      (w : ℕ) (b : w ∈ m \ E) (ne : i ≠ j) (nw : g i ≠ w) :
      f i ∈ φ (replaceAt E j w) := by
    have d := (out i p).1
    have a := replaceAt_mem e p d
    have y : j ∈ replaceAt E i (g i) := mem_insert_of_mem (mem_erase.mpr ⟨ne.symm,r⟩)
    have no : w ∉ replaceAt E i (g i) := fun h =>
      (mem_sdiff.mp b).2 (mem_of_mem_erase ((mem_insert.mp h).resolve_left nw.symm))
    have step := replaceAt_mem a y (mem_sdiff.mpr ⟨(mem_sdiff.mp b).1,no⟩)
    refine R.corner e step a (replaceAt_mem e r b) ?_ (s i p) (l i p)
    have := replaceAt_sum t p (mem_sdiff.mp d).2
    have := replaceAt_sum t r (mem_sdiff.mp b).2
    have := replaceAt_sum t y no
    omega
  have one : Set.InjOn f E := by
    intro i p j r h
    by_contra n
    exact l j r (h ▸ survive i p j r _ (out j r).1 n (fun v => n (inj p r v)))
  refine ⟨f,one,eq_of_subset_of_card_le (image_subset_iff.mpr s) ?_,?_⟩
  · rw [card_image_of_injOn one,(mem_powersetCard.mp (R.into _ e)).2,(mem_powersetCard.mp e).2]
  intro j r
  apply image_subset_iff.mpr
  intro i p
  obtain ⟨ne,a⟩ := mem_erase.mp p
  exact survive i a j r _ q ne (out i a).2

/-- The extra point contributes a common label in the k adjacent groups. -/
theorem labelling (e : E ∈ m.powersetCard k) (q : z ∈ m \ E)
    (pos : 0 < k) (hm : 2*k+1 ≤ m.card) : ∃ f u, Labelling E z φ f u := by
  obtain ⟨f,one,onto,stay⟩ := R.old_labels e q hm
  have sz := (mem_powersetCard.mp e).2
  obtain ⟨i,p⟩ := card_pos.mp (show 0 < E.card by omega)
  obtain ⟨g,_,out⟩ := alternatives e q hm
  obtain ⟨w,n⟩ := out i p
  have a := replaceAt_mem e p q
  have b := replaceAt_mem e p w
  have different : replaceAt E i z ≠ replaceAt E i (g i) := by
    intro h
    have r : z ∈ replaceAt E i (g i) := h ▸ (mem_insert_self z (E.erase i))
    exact (mem_sdiff.mp q).2 (mem_of_mem_erase ((mem_insert.mp r).resolve_left n.symm))
  obtain ⟨u,s,l⟩ := R.distinct a b different
  have common (j : ℕ) (r : j ∈ E) : u ∈ φ (replaceAt E j z) := by
    refine R.corner a (replaceAt_mem e r w) b (replaceAt_mem e r q) ?_ s l
    have := replaceAt_sum t p (mem_sdiff.mp q).2
    have := replaceAt_sum t p (mem_sdiff.mp w).2
    have := replaceAt_sum t r (mem_sdiff.mp q).2
    have := replaceAt_sum t r (mem_sdiff.mp w).2
    omega
  have fresh : u ∉ φ E := by
    intro h
    obtain ⟨j,r,hj⟩ := mem_image.mp (onto.symm ▸ h : u ∈ E.image f)
    have sub : φ E ⊆ φ (replaceAt E j z) := by
      have decomp : insert u ((E.erase j).image f) = φ E := by
        rw [← hj,← image_insert,insert_erase r,onto]
      rw [← decomp]
      exact insert_subset (common j r) (stay j r)
    have eq := eq_of_subset_of_card_le sub
      ((mem_powersetCard.mp (R.into _ (replaceAt_mem e r q))).2.trans
        (mem_powersetCard.mp (R.into _ e)).2.symm).le
    exact (mem_sdiff.mp q).2 ((R.inj e (replaceAt_mem e r q) eq).symm ▸ mem_insert_self _ _)
  refine ⟨f,u,one,onto,fresh,?_⟩
  intro j r
  refine eq_of_subset_of_card_le (insert_subset (common j r) (stay j r)) ?_
  have sub : (E.erase j).image f ⊆ φ E := by rw [← onto]; exact image_mono f (erase_subset _ _)
  rw [card_insert_of_notMem (fun t => fresh (sub t)),
    card_image_of_injOn (one.mono (coe_subset.mpr (erase_subset _ _))),
    card_erase_of_mem r,(mem_powersetCard.mp (R.into _ (replaceAt_mem e r q))).2]
  omega

end ResidueBlock
end Erdos338.Overlap.Scales
