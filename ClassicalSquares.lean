import Towers
import Mathlib.NumberTheory.SumFourSquares

/-! Classical squares as a concrete structural application. -/
namespace Erdos338.Shadow
open Multiset Erdos338.Trades Filter

theorem lower {A : Set ℕ} (hi : ∀ a ∈ A, Cone a) (t : ℕ) (ho : HasOrder A t) : 4 ≤ t := by
  by_contra! h
  obtain ⟨N,hn⟩ := eventually_atTop.mp ho
  obtain ⟨u,hu,hc,e⟩ := hn (8*N+7) (by omega)
  have w := pad_word (h:=3) hu (by omega)
  have s := (pad_sum 3 u).trans e
  obtain ⟨a,b,c,he⟩ := three w.2
  rw [he] at w s
  have ra := residues (in_alphabet hi (w.1 a (by simp)))
  have rb := residues (in_alphabet hi (w.1 b (by simp)))
  have rc := residues (in_alphabet hi (w.1 c (by simp)))
  simp only [sum_cons,sum_zero] at s
  omega

theorem strip {A : Set ℕ} {u : Multiset ℕ} (hu : ∀ x ∈ u, x ∈ alphabet A) :
    ∃ v : Multiset ℕ, (∀ x ∈ v, x ∈ A) ∧ v.card ≤ u.card ∧ v.sum = u.sum := by
  induction u using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @cons a u ih =>
    obtain ⟨v,hv,hc,he⟩ := ih (fun x hx => hu x (mem_cons_of_mem hx))
    rcases Set.mem_insert_iff.mp (hu a (mem_cons_self _ _)) with rfl|ha
    · exact ⟨v,hv,by rw [card_cons]; omega, by simp [he]⟩
    · refine ⟨a ::ₘ v,?_,by simpa using hc,by simp [he]⟩
      intro x hx
      rcases mem_cons.mp hx with rfl|h
      · exact ha
      · exact hv x h

theorem upper {A : Set ℕ} (hs : squares ⊆ A) : HasOrder A 4 := by
  have incl (a : ℕ) : a^2 ∈ alphabet A := by
    rcases Nat.eq_zero_or_pos a with rfl|ha
    · simp [alphabet]
    · exact Set.mem_insert_of_mem _ (hs ⟨a,ha,rfl⟩)
  apply Eventually.of_forall
  intro n
  obtain ⟨a,b,c,d,he⟩ := Nat.sum_four_squares n
  let u := a^2 ::ₘ b^2 ::ₘ c^2 ::ₘ d^2 ::ₘ (0 : Multiset ℕ)
  have hu : ∀ x ∈ u, x ∈ alphabet A := by
    intro x hx
    simp only [u,mem_cons,notMem_zero,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> apply incl
  obtain ⟨v,hv,vc,vs⟩ := strip hu
  exact ⟨v,hv,by simpa [u] using vc,vs.trans (by simpa [u,Nat.add_assoc] using he)⟩

theorem between {A : Set ℕ} (hs : squares ⊆ A) (hi : ∀ a ∈ A, Cone a) :
    basisOrder A = 4 ∧ 4 < restrictedOrder A ∧ ¬SparseRule A 4 := by
  refine ⟨le_antisymm (basisOrder_le (upper hs)) ?_, high_order hi,
    fun hr => rules_fail hi (upper hs) ((prune A 4).mpr hr)⟩
  exact le_iInf fun t => le_iInf fun ht => ENat.natCast_le_natCast.mpr (lower hi t ht)

theorem classical_squares :
    basisOrder squares = 4 ∧ 4 < restrictedOrder squares ∧ ¬SparseRule squares 4 := by
  apply between (Set.Subset.refl _)
  rintro a ⟨x,_,rfl⟩
  exact square x

end Erdos338.Shadow
