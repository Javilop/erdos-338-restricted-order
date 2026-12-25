import DenseOverlap

/-! Preserving parallelograms on a small subfamily of the uniform layer. -/
set_option autoImplicit false
namespace Erdos338.Overlap.Stencil
open Finset

variable {k i j : ℕ} {G C : Finset (Finset ℕ)} {A B D E J : Finset ℕ}
    {x t g : ℕ → ℕ} {φ : Finset ℕ → Finset ℕ}

structure Patch (G : Finset (Finset ℕ)) (k : ℕ) (x t : ℕ → ℕ)
    (φ : Finset ℕ → Finset ℕ) : Prop where
  sid : Strong x k
  size : ∀ a ∈ G, (φ a).card = k
  wt : ∀ a ∈ G, (∑ i ∈ φ a, x i) = ∑ i ∈ a, t i
  inj : Set.InjOn φ (G : Set (Finset ℕ))

theorem Patch.restrict (R : Patch G k x t φ) (s : C ⊆ G) : Patch C k x t φ :=
  ⟨R.sid,fun a p => R.size a (s p),fun a p => R.wt a (s p),R.inj.mono (coe_subset.mpr s)⟩

theorem Patch.loss (R : Patch G k x t φ) (a : A ∈ G) (b : B ∈ G) (ne : A ≠ B) :
    ∃ u ∈ φ A, u ∉ φ B :=
  not_subset.mp fun sub => ne (R.inj a b
    (eq_of_subset_of_card_le sub ((R.size B b).trans (R.size A a).symm).le))

theorem Patch.transport (R : Patch G k x t φ) (a : A ∈ G) (b : B ∈ G)
    (d : D ∈ G) (e : E ∈ G)
    (eq : (∑ i ∈ A, t i) + (∑ i ∈ B, t i) = (∑ i ∈ D, t i) + (∑ i ∈ E, t i)) :
    (φ A).val + (φ B).val = (φ D).val + (φ E).val :=
  R.sid _ _ _ _ (R.size _ a) (R.size _ b) (R.size _ d) (R.size _ e)
    (by rwa [R.wt _ a,R.wt _ b,R.wt _ d,R.wt _ e])

/-- An old label lost on one side of a parallelogram must survive on
the other side, and cannot occur at the opposite corner. -/
theorem corner (eq : A.val + B.val = D.val + E.val) (p : i ∈ A) (q : i ∉ D) :
    i ∈ E ∧ i ∉ B := by
  constructor
  · have h : i ∈ A.val + B.val := Multiset.mem_add.mpr (.inl p)
    rw [eq,Multiset.mem_add] at h
    exact h.resolve_left q
  intro h
  have b := congrArg (Multiset.count i) eq
  rw [Multiset.count_add,Multiset.count_add,Multiset.count_eq_zero.mpr q] at b
  have := Multiset.nodup_iff_count_le_one.mp E.nodup i
  have := Multiset.count_pos.mpr (show i ∈ A.val from p)
  have := Multiset.count_pos.mpr (show i ∈ B.val from h)
  omega

/-- Replace all positions in U by their partners on the other side. -/
def slide (E : Finset ℕ) (g : ℕ → ℕ) (U : Finset ℕ) := (E \ U) ∪ U.image g

theorem slide_step (inj : Set.InjOn g E) (out : ∀ i ∈ E, g i ∈ J \ E)
    (s : A ⊆ E) (p : i ∈ E) (n : i ∉ A) :
    i ∈ slide E g A ∧ g i ∈ J \ slide E g A ∧
    slide E g (insert i A) = replaceAt (slide E g A) i (g i) := by
  have fresh : i ∉ A.image g := by
    rintro h
    obtain ⟨j,r,hj⟩ := mem_image.mp h
    exact (mem_sdiff.mp (out j (s r))).2 (hj.symm ▸ p)
  refine ⟨mem_union_left _ (mem_sdiff.mpr ⟨p,n⟩),mem_sdiff.mpr ⟨(mem_sdiff.mp (out i p)).1,?_⟩,?_⟩
  · intro h
    rcases mem_union.mp h with u|u
    · exact (mem_sdiff.mp (out i p)).2 (mem_sdiff.mp u).1
    obtain ⟨j,r,hj⟩ := mem_image.mp u
    exact n ((inj (s r) p hj) ▸ r)
  ext a
  by_cases ha : a = i
  · subst a
    have ne : i ≠ g i := fun h => (mem_sdiff.mp (out i p)).2 (h ▸ p)
    simp [slide,replaceAt,ne,fresh]
  simp [slide,replaceAt,ha]

end Erdos338.Overlap.Stencil
