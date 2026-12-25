import Derivative
import Law

/-! One positive degree in the multiplier algebra gives a full tail theorem,
    even if equality fails. No density or Kneser hypothesis is needed. -/
noncomputable section
namespace Erdos338.Dilations
open Finset Filter Polynomial
variable {A : Set ℕ} {h d : ℕ}

theorem shift_hit (hs : shift A h d) {n : ℕ} (hn : Hits A h n) :
    Hits A h (d+n) := necessary (hs n (full hn (point h)))

theorem eventually_mod (hd : 0 < d) (hs : shift A h d) :
    ∀ᶠ n in atTop, Hits A h n ↔ Allows A h d (n % d) := by
  have hall : ∀ᶠ n in atTop, ∀ r ∈ range d, Allows A h d r → n % d = r → Hits A h n := by
    refine (eventually_all_finset _).2 ?_
    intro r _
    by_cases hr : Allows A h d r
    · obtain ⟨t, ht, he⟩ := hr
      filter_upwards [eventually_ge_atTop t] with n hn
      intro _ hr
      have hh : t ≡ n [MOD d] := he.trans hr.symm
      obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hn).mp hh
      have hn' : k*d+t = n := by rw [Nat.mul_comm, ← hk, Nat.sub_add_cancel hn]
      exact hn' ▸ shift_hit (shift_mul hs k) ht
    · exact Eventually.of_forall fun _ h' => False.elim (hr h')
  filter_upwards [hall] with n hn
  exact ⟨fun h => ⟨n,h,rfl⟩, fun h => hn _ (mem_range.mpr (Nat.mod_lt n hd)) h rfl⟩

theorem lead_shift {P : ℚ[X]} (hp : P ∈ multipliers A h) (hd : 0 < P.natDegree) :
    shift A h P.natDegree :=
  support_shift hp (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hd))

theorem local_test {P : ℚ[X]} (hp : P ∈ multipliers A h) (hd : 0 < P.natDegree) :
    HasRestrictedOrder A h ↔ ∀ r < P.natDegree, Allows A h P.natDegree r :=
  eventually_iff_full hd (eventually_mod hd (lead_shift hp hd))

/-- Once a single multiplier has been found the answer is determined by one modulus. -/
theorem local_equality (ho : HasOrder A h) (hm : ∀ t, HasOrder A t → h ≤ t)
    {P : ℚ[X]} (hp : P ∈ multipliers A h) (hd : 0 < P.natDegree) :
    restrictedOrder A = basisOrder A ↔ ∀ r < P.natDegree, Allows A h P.natDegree r :=
  equality_by_residues ho hm hd (eventually_mod hd (lead_shift hp hd))

/-- Every occupied class has unbounded supply. -/
def supply (A B : Set ℕ) : Prop :=
  ∀ d : ℕ, 0 < d → ∀ a ∈ A, ∀ L : ℕ, ∃ b ∈ B, L < b ∧ b ≡ a [MOD d]

def abundant (A : Set ℕ) : Prop := supply A A

variable {B : Set ℕ}

theorem lift_list (ha : supply A B) (hd : 0 < d)
    {u : Multiset ℕ} (hu : ∀ a ∈ u, a ∈ A) :
    ∃ S : Finset ℕ, (∀ a ∈ S, a ∈ B) ∧ S.card = u.card ∧ (∑ a ∈ S, a) ≡ u.sum [MOD d] := by
  induction u using Multiset.induction_on with
  | empty => exact ⟨∅, by simp [Nat.ModEq]⟩
  | @cons a u ih =>
    obtain ⟨S, hS, hC, hE⟩ := ih (fun x hx => hu x (Multiset.mem_cons_of_mem hx))
    obtain ⟨b, hb, hB, he⟩ := ha d hd a (hu _ (Multiset.mem_cons_self _ _)) (S.sup id)
    have hne : b ∉ S := fun hh => (not_le_of_gt hB) (le_sup (f:=id) hh)
    refine ⟨insert b S, ?_, ?_, ?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl|hs
      · exact hb
      exact hS x hs
    · rw [card_insert_of_notMem hne, hC, Multiset.card_cons]
    · rw [sum_insert hne, Multiset.sum_cons]
      exact he.add hE

theorem full_local (ha : supply A B) (ho : HasOrder A h) (hd : 0 < d) :
    ∀ r < d, Allows B h d r := by
  intro r hr
  obtain ⟨N, hN⟩ := eventually_atTop.mp ho
  have ht : N ≤ r + d * N := by
    have := Nat.mul_le_mul_right N hd
    omega
  obtain ⟨u, hu, hc, he⟩ := hN _ ht
  obtain ⟨S, hS, hC, hE⟩ := lift_list ha hd hu
  refine ⟨_, ⟨S, hS, hC.le.trans hc, rfl⟩, ?_⟩
  rw [show (∑ a ∈ S, a) % d = u.sum % d from hE, he]
  simp [Nat.mod_eq_of_lt hr]

theorem nonconstant (ha : abundant A) (ho : HasOrder A h) :
    HasRestrictedOrder A h ↔ ∃ P ∈ multipliers A h, 0 < P.natDegree := by
  constructor
  · intro hs
    obtain ⟨P, hp, hd, _⟩ := (differential_iff _ _).mp hs
    exact ⟨P,hp,hd⟩
  · rintro ⟨P, hp, hd⟩
    exact (local_test hp hd).mpr (full_local ha ho hd)

end Erdos338.Dilations
