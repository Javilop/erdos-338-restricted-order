import StencilDense
import OrderCriterion

/-! An adaptive score using the whole column budget and the fraction of omitted groups. -/
set_option autoImplicit false
namespace Erdos338.Overlap.Stencil
open Finset

variable {A : Set ℕ} {h k : ℕ} {R : Multiset ℕ} {P Y : ℕ → Multiset ℕ}
    {I J : Finset ℕ} {c : ℕ → Fin h} {G : Finset (Finset ℕ)} {φ : Finset ℕ → Finset ℕ}

/-- The two costs can be traded against one another, even arbitrarily
close to unit mean slot deficit. No fixed slack is required. -/
def affordable (k : ℕ) (Y : ℕ → Multiset ℕ) (J : Finset ℕ) (c : ℕ → Fin h)
    (G : Finset (Finset ℕ)) : Prop :=
  5*k * ((J.powersetCard k) \ G).card * J.card +
    (∑ i ∈ J, offset Y c i) * (J.powersetCard k).card < J.card * (J.powersetCard k).card

def budget_test (A : Set ℕ) (h k : ℕ) : Prop :=
  ∃ N : ℕ, ∀ (I : Finset ℕ), N ≤ I.card →
    ∀ R P, Flower A h R P (I : Set ℕ) →
    (∀ i ∈ I, active A h R (P i)) →
    ∃ (Y : ℕ → Multiset ℕ) (J : Finset ℕ) (c : ℕ → Fin h) (G : Finset (Finset ℕ))
      (φ : Finset ℕ → Finset ℕ), width k ≤ J.card ∧
      (∀ i ∈ J, (∀ a ∈ Y i, a ∈ A) ∧ (Y i).card ≤ h) ∧
      affordable k Y J c G ∧ G ⊆ J.powersetCard k ∧
      (∀ e ∈ G, φ e ∈ I.powersetCard k) ∧ Set.InjOn φ (G : Set (Finset ℕ)) ∧
      (∀ e ∈ G, surplus k R P Y (φ e) e) ∧
      (∀ e ∈ G, (∑ i ∈ φ e, mass R P i) = ∑ j ∈ e, (Y j).sum)

theorem fits (p : perfect A h k) : budget_test A h k := by
  obtain ⟨N,hn⟩ := p
  refine ⟨N,?_⟩
  intro I size R P f a
  obtain ⟨Y,J,c,φ,m,cost⟩ := hn I size R P f a
  refine ⟨Y,J,c,_,φ,m.length,m.output,?_,m.sub,m.into,m.injective,m.high,m.sums⟩
  have v := m.length
  unfold width at v
  have big := Nat.mul_pos (by omega : 0 < J.card) (Nat.choose_pos (show k ≤ J.card by omega))
  simpa [affordable,cost] using big

theorem simple_coincidence {x : ℕ → ℕ} (p : 0 < k) (hm : width k ≤ J.card)
    (cost : affordable k Y J c G) (R : Patch G k x (fun i => (Y i).sum) φ) :
    ∃ i ∈ J, (Y i).Nodup ∧ ∃ e ∈ G, ∃ u ∈ φ e, x u = (Y i).sum := by
  let L := J.filter (fun i => offset Y c i = 0)
  have size : J.card ≤ L.card + ∑ i ∈ J, offset Y c i := by
    have le : (J.filter (fun i => ¬ offset Y c i = 0)).card ≤ ∑ i ∈ J, offset Y c i := by
      rw [card_filter]
      refine sum_le_sum ?_
      intro i _
      split <;> omega
    exact (card_filter_add_card_filter_not (s:=J) (fun i => offset Y c i = 0)).symm.le.trans
      (Nat.add_le_add_left le _)
  by_contra! h
  have b := missing_fraction p hm R (show L ⊆ J from filter_subset _ _)
    (fun i a => h i (mem_filter.mp a).1 (clean_word (mem_filter.mp a).2))
  apply cost.not_ge
  have v := Nat.mul_le_mul_right (J.powersetCard k).card size
  rw [Nat.add_mul] at v
  exact v.trans (Nat.add_le_add_right b _)

theorem budget_reverse (hk : 2 ≤ k) (ho : HasOrder A h) (pass : budget_test A h k) :
    HasRestrictedOrder A h := by
  by_contra fail
  obtain ⟨R,P,f,s,e⟩ := bad_flower hk ho fail
  obtain ⟨N,hn⟩ := pass
  have a (i : ℕ) (_ : i ∈ range N) := no_repair (f.petals i (Set.mem_univ _)) (e i)
  obtain ⟨Y,J,c,G,φ,size,rows,cost,_,into,inj,_,sums⟩ :=
    hn (range N) (by simp) R P (f.mono (Set.subset_univ _)) a
  have check : Patch G k (mass R P) (fun i => (Y i).sum) φ :=
    ⟨s,fun v p => (mem_powersetCard.mp (into v p)).2,sums,inj⟩
  obtain ⟨i,r,nd,_,_,u,_,eq⟩ := simple_coincidence (by omega) size cost check
  let S : Finset ℕ := ⟨Y i,nd⟩
  exact e u ⟨S,(rows i r).1,(rows i r).2,(Finset.sum_val S).symm.trans eq.symm⟩

theorem budget_equivalence (hk : 2 ≤ k) (ho : HasOrder A h) :
    (HasRestrictedOrder A h ↔ budget_test A h k) ∧ (budget_test A h k ↔ perfect A h k) := by
  have pos := fun h' : HasRestrictedOrder A h => full_overlap h' (positive_order ho) k
  exact ⟨⟨fun h => fits (pos h),budget_reverse hk ho⟩,
    ⟨fun p => pos (budget_reverse hk ho p),fits⟩⟩

end Erdos338.Overlap.Stencil
