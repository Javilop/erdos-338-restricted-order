import Relations
import Mathlib.Tactic.Choose

import Erdos338.Defs

/-! The ordinary and restricted orders here are the definitions from
    Rahim Iqbal’s pinned project, checked against Formal Conjectures.
    The progression test uses only ordinary words. -/
namespace Erdos338
open Filter

theorem expansion_of_restricted {A D : Set ℕ} {h : ℕ} (hD : 0 ∉ D)
    (hr : HasRestrictedOrder A h) : Expansion A h D := by
  classical
  obtain ⟨N, hN⟩ := eventually_atTop.mp hr
  refine ⟨(box h N).card, ?_⟩
  intro X hx
  let L := X.filter fun u => N ≤ u.sum
  let S := X.filter fun u => ¬N ≤ u.sum
  have hc : L.card + S.card = X.card :=
    Finset.card_filter_add_card_filter_not (s := X) (fun u => N ≤ u.sum)
  have hs : S ⊆ box h N := by
    intro u hu
    obtain ⟨hu, hn⟩ := Finset.mem_filter.mp hu
    exact mem_box (hx u hu).1.2.le (by omega)
  have choice : ∀ u ∈ L, ∃ v, Word A h v ∧ u.sum = v.sum ∧ v ∉ X := by
    intro u hu
    obtain ⟨s, ha, hc', he⟩ := hN u.sum (Finset.mem_filter.mp hu).2
    have hu' : ∀ a ∈ s.val, a ∈ A := fun a hh => ha a hh
    refine ⟨pad h s.val, pad_word hu' hc', ?_, fun hv =>
      pad_unmarked hD h s (hx _ hv).2⟩
    rw [pad_sum, Finset.sum_val]
    exact he.symm
  choose! f hf using choice
  let g (u : Multiset ℕ) := (u, f u)
  have hinj : Function.Injective g := fun _ _ he => congrArg Prod.fst he
  refine ⟨L.image g, ?_, ?_⟩
  · rw [Finset.card_image_of_injective L hinj]
    have := Finset.card_le_card hs
    omega
  · intro p hp
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨(Finset.mem_filter.mp hu).1, hf u hu⟩

/-- All but finitely many ordinary weights survive the expansion test.
    The input is a bound for all finite families of marked ordinary words. -/
theorem finite_failures {A D : Set ℕ} {h : ℕ} (hD : Stable A h D)
    (hx : Expansion A h D) :
    {n : ℕ | (∃ u, Word A h u ∧ u.sum = n) ∧
      ¬∃ s : Finset ℕ, (∀ a ∈ s, a ∈ A) ∧ s.card ≤ h ∧ ∑ a ∈ s, a = n}.Finite := by
  classical
  obtain ⟨K, hK⟩ := hx
  by_contra hinf
  obtain ⟨T, ht, hsize⟩ := Set.Infinite.exists_subset_card_eq hinf (K+1)
  let N := T.max' (Finset.card_pos.mp (by omega))
  let X := (box h N).filter fun u => Word A h u ∧ u.sum ∈ T
  have memX (u : Multiset ℕ) : u ∈ X ↔ Word A h u ∧ u.sum ∈ T := by
    refine ⟨fun he => (Finset.mem_filter.mp he).2, fun he => Finset.mem_filter.mpr ⟨?_, he⟩⟩
    exact mem_box he.1.2.le (Finset.le_max' T _ he.2)
  have hsub : T ⊆ X.image Multiset.sum := by
    intro n hn
    obtain ⟨u, hu, he⟩ := (ht hn).1
    exact Finset.mem_image.mpr ⟨u, (memX u).mpr ⟨hu, he.symm ▸ hn⟩, he⟩
  have bound : T.card ≤ X.card := (Finset.card_le_card hsub).trans Finset.card_image_le
  have hmark : ∀ u ∈ X, Word A h u ∧ Mark D u := by
    intro u hu
    obtain ⟨hw, hi⟩ := (memX _).mp hu
    refine ⟨hw, ?_⟩
    by_contra hn
    have hq : Quotas D u := fun a ha =>
      le_of_not_gt fun hh => hn ⟨a, ha, hh⟩
    exact (ht hi).2 (repair (hD u.sum) (m := u) ⟨hw.1, hw.2.le, rfl⟩ hq)
  obtain ⟨E, hcard, he⟩ := hK X hmark
  obtain ⟨e, hem⟩ := Finset.card_pos.mp (show 0 < E.card by omega)
  obtain ⟨hu, hv, heq, hout⟩ := he e hem
  exact hout ((memX _).mpr ⟨hv, heq ▸ ((memX _).mp hu).2⟩)

theorem restricted_of_expansion {A D : Set ℕ} {h : ℕ} (hD : Stable A h D)
    (ho : HasOrder A h) (hx : Expansion A h D) : HasRestrictedOrder A h := by
  obtain ⟨M, hM⟩ := (finite_failures hD hx).bddAbove
  filter_upwards [ho, eventually_ge_atTop (M+1)] with n hn hm
  obtain ⟨u, hu, hc, he⟩ := hn
  by_contra hbad
  have : n ≤ M := hM (show (∃ v, Word A h v ∧ v.sum = n) ∧ _ from
    ⟨⟨pad h u, pad_word hu hc, (pad_sum _ _).trans he⟩, hbad⟩)
  omega

theorem locked_iff {A : Set ℕ} {h : ℕ} (ho : HasOrder A h) :
    HasRestrictedOrder A h ↔ Expansion A h (locked A h) := by
  exact ⟨expansion_of_restricted (fun h0 => (Nat.lt_irrefl _) ((locked_low A h h0).2.1)),
    restricted_of_expansion (locked_stable A h) ho⟩

end Erdos338
