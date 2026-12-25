import Assignments

namespace Erdos338.Overlap
open Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {A : Set ℕ} {h k : ℕ} {R : Multiset ℕ} {P Y : ℕ → Multiset ℕ}
    {I J : Finset ℕ}

/-- Only relations of order at most h minus the size of the petal occur here. -/
def active (A : Set ℕ) (h : ℕ) (R p : Multiset ℕ) : Prop :=
  ¬∃ C : Finset ℕ, (∀ a ∈ C, a ∈ A) ∧ C.card + p.card ≤ h ∧
    (C.val + p).Nodup ∧ C.val.sum = R.sum

theorem private_label {s : Finset ℕ} {p : Multiset ℕ}
    (act : active A h R p) (hs : ∀ a ∈ s, a ∈ A) (hc : s.card ≤ h)
    (w : s.val.sum = (R + p).sum) :
    ∃ a ∈ p, s.val.count a < p.count a := by
  by_contra! hno
  have hp : p ≤ s.val := by
    apply Multiset.le_iff_count.mpr
    intro a
    by_cases ha : a ∈ p
    · exact hno a ha
    · simp [Multiset.count_eq_zero.mpr ha]
  let d := s.val - p
  have hd : d + p = s.val := tsub_add_cancel_of_le hp
  have dl : d ≤ s.val := tsub_le_self
  have nd : d.Nodup := Multiset.nodup_of_le dl s.nodup
  let C : Finset ℕ := ⟨d,nd⟩
  apply act
  refine ⟨C, fun a ha => hs a (Multiset.mem_of_le dl ha), ?_, ?_, ?_⟩
  · have eq := congrArg Multiset.card hd
    change d.card + p.card ≤ h
    simpa [Multiset.card_add, hc] using eq.le.trans hc
  · change (d+p).Nodup
    rw [hd]
    exact s.nodup
  · change d.sum = R.sum
    rw [← hd, Multiset.sum_add, Multiset.sum_add] at w
    omega

theorem no_repair {p : Multiset ℕ} (a : ∀ x ∈ p, x ∈ A ∧ 0 < x)
    (bad : ¬∃ s : Finset ℕ, (∀ x ∈ s, x ∈ A) ∧ s.card ≤ h ∧
      ∑ x ∈ s, x = (R+p).sum) : active A h R p := by
  rintro ⟨C,c,d,nd,w⟩
  let s : Finset ℕ := ⟨C.val+p,nd⟩
  apply bad
  refine ⟨s, ?_, ?_, ?_⟩
  · intro x hx
    rcases Multiset.mem_add.mp (show x ∈ C.val+p from hx) with l | r
    · exact c x l
    · exact (a x r).1
  · change (C.val+p).card ≤ h
    rwa [Multiset.card_add]
  · change ∑ x ∈ s, id x = _
    rw [← Finset.sum_val]
    change (C.val+p).sum = _
    rw [Multiset.sum_add, w, Multiset.sum_add]

end
end Erdos338.Overlap
