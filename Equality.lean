import Expansion

open Filter
namespace Erdos338

theorem order_of_restricted {A : Set ℕ} {h : ℕ} (hr : HasRestrictedOrder A h) :
    HasOrder A h := by
  filter_upwards [hr] with n hn
  obtain ⟨s, ha, hc, he⟩ := hn
  exact ⟨s.val, fun a hh => ha a hh, hc, (Finset.sum_val _).trans he⟩

theorem basisOrder_le {A : Set ℕ} {h : ℕ} (ho : HasOrder A h) :
    basisOrder A ≤ (h : ℕ∞) :=
  iInf_le_of_le h (iInf_le_of_le ho le_rfl)

theorem restrictedOrder_le {A : Set ℕ} {h : ℕ} (hr : HasRestrictedOrder A h) :
    restrictedOrder A ≤ (h : ℕ∞) :=
  iInf_le_of_le h (iInf_le_of_le hr le_rfl)

theorem ordinary_le_restricted (A : Set ℕ) : basisOrder A ≤ restrictedOrder A :=
  le_iInf fun _ => le_iInf fun hr => basisOrder_le (order_of_restricted hr)

theorem attained_restricted {A : Set ℕ} {h : ℕ} (hu : restrictedOrder A ≤ (h : ℕ∞)) :
    HasRestrictedOrder A h := by
  by_contra hf
  have ha : (↑(h+1) : ℕ∞) ≤ restrictedOrder A := by
    refine le_iInf fun t => le_iInf fun ht => ENat.natCast_le_natCast.mpr ?_
    by_contra! hsmall
    apply hf
    filter_upwards [ht] with n hn
    obtain ⟨s, hs, hcard, he⟩ := hn
    exact ⟨s, hs, by omega, he⟩
  have := ENat.natCast_le_natCast.mp (ha.trans hu)
  omega

/-- The order on the right is ordinary. The tests are balanced additive relations
    between ordinary words, with a marking given by one progression closure. -/
def relation_test.answer (A : Set ℕ) : Prop :=
  ∃ h : ℕ, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧ Expansion A h (locked A h)

theorem relation_test :
    ∀ A : Set ℕ, (∃ h, HasOrder A h) →
      (restrictedOrder A = basisOrder A ↔ relation_test.answer A) := by
  classical
  intro A ho
  constructor
  · intro he
    have hh := Nat.find_spec ho
    refine ⟨Nat.find ho, hh, fun _ ht => Nat.find_min' ho ht, (locked_iff hh).mp ?_⟩
    exact attained_restricted (he.le.trans (basisOrder_le hh))
  · rintro ⟨h, hh, hmin, hx⟩
    refine le_antisymm ((restrictedOrder_le ((locked_iff hh).mpr hx)).trans ?_)
      (ordinary_le_restricted A)
    exact le_iInf fun t => le_iInf fun ht => ENat.natCast_le_natCast.mpr (hmin t ht)

/-- Nonrecursive alternative. Every marked centre is recognized by its prefix through 2a. -/
theorem eq_order_low {A : Set ℕ} {h : ℕ} (ho : HasOrder A h)
    (hmin : ∀ t, HasOrder A t → h ≤ t) :
    restrictedOrder A = basisOrder A ↔ Expansion A h (Low A h) := by
  constructor
  · intro he
    exact expansion_of_restricted (fun h0 => (Nat.lt_irrefl _) h0.2.1)
      (attained_restricted (he.le.trans (basisOrder_le ho)))
  · intro hx
    refine (relation_test A ⟨h, ho⟩).mpr ⟨h, ho, hmin, (locked_iff ho).mp ?_⟩
    exact restricted_of_expansion (low_stable A h) ho hx

end Erdos338
