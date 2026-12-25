import ShortDisplay
import Spaced

namespace Erdos338.Overlap
open Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {A : Set ℕ} {h k : ℕ} {R : Multiset ℕ} {P Y : ℕ → Multiset ℕ}
    {I J : Finset ℕ}

open Stencil
variable {T : Finset (Finset ℕ)} {F : Finset ℕ} {q : ℕ}

/-- A finite set meets the petal support of each failed instance of
the prescribed size. The set may occur freely in the root. -/
def covers (A : Set ℕ) (h k q : ℕ) (T : Finset (Finset ℕ))
    (F : Finset ℕ) (useSpacing : Bool) : Prop :=
  ∀ (I : Finset ℕ), I.card = q → ∀ R P, Flower A h R P I →
    (∀ i ∈ I, active A h R (P i)) → beyond F P I →
    (useSpacing = true → spaced h P I) → ∃ Y φ, Display A h k T R P I Y φ

theorem cover_forward (sub : T ⊆ (range (width k)).powersetCard k)
    (wide : sufficient h k ≤ q) (hr : HasRestrictedOrder A h) :
    ∃ F, covers A h k q T F false := by
  obtain ⟨N,lift⟩ := Filter.eventually_atTop.mp hr
  refine ⟨range N,?_⟩
  intro I sz R P f act high _
  refine short_display sub f act (Subset.refl _) (by rwa [sz]) ?_
  intro i p
  obtain ⟨a,u⟩ := Multiset.card_pos_iff_exists_mem.mp (f.nonempty i p)
  have bound : N ≤ a := le_of_not_gt (fun z => high i p a u (mem_range.mpr z))
  exact lift _ (bound.trans (symbol_le_total (Multiset.mem_add.mpr (.inr u))))

theorem covers.spaced_version (g : covers A h k q T F false) :
    covers A h k q T F true := by
  intro I sz R P f act high _
  exact g I sz R P f act high (by simp)

theorem cover_reverse (d : Detects k T) (hk : 2 ≤ k) (ho : HasOrder A h)
    (g : covers A h k q T F true) : HasRestrictedOrder A h := by
  by_contra fail
  obtain ⟨R,P,f,s,e⟩ := bad_flower hk ho fail
  obtain ⟨I,sz,dist,high⟩ := f.sample F q
  have act (i : ℕ) (_ : i ∈ I) := no_repair (f.petals i (Set.mem_univ _)) (e i)
  obtain ⟨Y,φ,m⟩ := g I sz R P (f.mono (Set.subset_univ _)) act high (fun _ => dist)
  have patch : Patch T k (mass R P) (fun i => (Y i).sum) φ := ⟨s,m.size,m.sums,m.inj⟩
  obtain ⟨_,_,u,_,eq⟩ := d patch
  obtain ⟨a,b⟩ := m.rows 0 (mem_range.mpr (by unfold width; omega))
  let S : Finset ℕ := ⟨Y 0,m.marked⟩
  exact e u ⟨S,a,b,(Finset.sum_val S).symm.trans eq.symm⟩

theorem cover_criterion (hk : 2 ≤ k) :
    ∃ T ⊆ (range (width k)).powersetCard k, T.card ≤ 5*k ∧
    ∀ A : Set ℕ, ∀ h q : ℕ, HasOrder A h → (2*h+1)*(2*k+1) ≤ q →
      (HasRestrictedOrder A h ↔ ∃ F, covers A h k q T F false) ∧
      ((∃ F, covers A h k q T F false) ↔ ∃ F, covers A h k q T F true) := by
  obtain ⟨T,sub,b,d⟩ := detector (show 0 < k by omega)
  refine ⟨T,sub,b,?_⟩
  intro A h q ho wide
  have a := cover_forward (A:=A) sub (show sufficient h k ≤ q from wide)
  have c : (∃ F, covers A h k q T F true) → HasRestrictedOrder A h := by
    rintro ⟨F,u⟩
    exact cover_reverse d hk ho u
  have l : (∃ F, covers A h k q T F false) → ∃ F, covers A h k q T F true := by
    rintro ⟨F,u⟩
    exact ⟨F,u.spaced_version⟩
  exact ⟨⟨a,c ∘ l⟩,⟨l,a ∘ c⟩⟩

end
end Erdos338.Overlap
