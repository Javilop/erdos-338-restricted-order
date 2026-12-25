import Petal
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Choose

/-! Simultaneously realize small prescribed patterns by one assignment. -/
namespace Erdos338.Overlap
open Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {β : Type*} [Fintype β] [Nonempty β]

def total (W : Finset ℕ) (g : W → β) (a : ℕ) : β :=
  if ha : a ∈ W then g ⟨a,ha⟩ else Classical.arbitrary _

def satisfies (D : Finset ℕ) (f g : ℕ → β) : Prop :=
  ∀ a ∈ D, g a = f a

def matching (W D : Finset ℕ) (f : ℕ → β) : Finset (W → β) :=
  univ.filter (fun g => satisfies D f (total W g))

theorem assignments {W D : Finset ℕ} (h : D ⊆ W) (f : ℕ → β) :
    Fintype.card (W → β) ≤ (matching W D f).card * Fintype.card β ^ D.card := by
  let fix (g : W → β) (a : W) := if a.val ∈ D then f a.val else g a
  let rest (g : W → β) (a : D) := g ⟨a.val, h a.property⟩
  have good (g : W → β) : fix g ∈ matching W D f := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    intro a ha
    simp [total, h ha, fix, ha]
  let F : (W → β) → (matching W D f) × (D → β) :=
    fun g => (⟨fix g,good g⟩,rest g)
  have ih : Function.Injective F := by
    intro g₁ g₂ he
    have e₁ : fix g₁ = fix g₂ := congrArg (fun z => z.1.val) he
    have e₂ : rest g₁ = rest g₂ := congrArg Prod.snd he
    funext a
    by_cases ha : a.val ∈ D
    · exact congrFun e₂ ⟨a.val, ha⟩
    · simpa only [fix, ite_eq_right ha] using congrFun e₁ a
  have b := Fintype.card_le_of_injective F ih
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fun (α:=↥D), Fintype.card_coe] at b
  exact b

theorem common_assignment {I : Finset ℕ} (D : ℕ → Finset ℕ)
    (f : ℕ → ℕ → β) {d : ℕ} (hd : ∀ i ∈ I, (D i).card ≤ d) :
    ∃ c : ℕ → β, ∃ J ⊆ I, I.card ≤ J.card * Fintype.card β ^ d ∧
      ∀ i ∈ J, satisfies (D i) (f i) c := by
  let W := I.biUnion D
  let S : Finset (W → β) := univ
  let K := Fintype.card β ^ d
  let G := fun g : W → β => I.filter (fun i => satisfies (D i) (f i) (total W g))
  have hs : S.Nonempty := univ_nonempty
  obtain ⟨g,_,mx⟩ := S.exists_max_image (fun g => (G g).card) hs
  have b : ∀ i ∈ I, S.card ≤ (matching W (D i) (f i)).card * K := by
    intro i hi
    have e : D i ⊆ W := fun a ha => mem_biUnion.mpr ⟨i,hi,ha⟩
    rw [show S = univ from rfl, card_univ]
    exact (assignments e (f i)).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (Fintype.card_pos (α:=β)) (hd i hi)))
  have count : (∑ i ∈ I, (matching W (D i) (f i)).card) =
      ∑ a ∈ S, (G a).card := by
    simp only [matching, G, S, card_filter]
    rw [sum_comm]
  have mass : S.card * I.card ≤ S.card * ((G g).card*K) := calc
    _ = ∑ _ ∈ I, S.card := by simp [Nat.mul_comm]
    _ ≤ ∑ i ∈ I, (matching W (D i) (f i)).card * K := sum_le_sum b
    _ = (∑ a ∈ S, (G a).card)*K := by rw [← sum_mul, count]
    _ ≤ (∑ _ ∈ S, (G g).card)*K := Nat.mul_le_mul_right _ (sum_le_sum mx)
    _ = _ := by simp [Nat.mul_assoc]
  exact ⟨total W g, G g, filter_subset _ _, Nat.le_of_mul_le_mul_left mass
    (card_pos.mpr hs), fun _ hi => (mem_filter.mp hi).2⟩

end
end Erdos338.Overlap
