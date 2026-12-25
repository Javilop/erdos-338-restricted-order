import Law
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.SDiff

namespace Erdos338

/-- Only h actual representatives per residue are ever needed.
If a class has fewer, all its elements are retained. -/
def Sample (A : Set ℕ) (h M : ℕ) (W : Finset ℕ) :=
  (∀ a ∈ W, a ∈ A) ∧ ∀ x ∈ A, x ∉ W →
    ∃ B : Finset ℕ, B ⊆ W ∧ B.card = h ∧ ∀ y ∈ B, y % M = x % M

theorem fibre (A : Set ℕ) (h M r : ℕ) :
    ∃ B : Finset ℕ, B.card ≤ h ∧ (∀ x ∈ B, x ∈ A ∧ x % M = r) ∧
        ∀ x ∈ A, x % M = r → x ∉ B → B.card = h := by
  classical
  let P := fun k : ℕ => ∃ T : Finset ℕ, T.card = k ∧ ∀ x ∈ T, x ∈ A ∧ x % M = r
  have p0 : P 0 := ⟨∅, rfl, by simp⟩
  obtain ⟨B, hc, hb⟩ := Nat.findGreatest_spec (Nat.zero_le h) p0
  have hle : B.card ≤ h := hc.trans_le (Nat.findGreatest_le _)
  refine ⟨B, hle, hb, ?_⟩
  intro x hx hr hout
  by_contra hf
  apply Nat.findGreatest_is_greatest (show Nat.findGreatest P h < B.card + 1 by omega)
    (show B.card + 1 ≤ h by omega)
  refine ⟨insert x B, Finset.card_insert_of_notMem hout, ?_⟩
  intro y hy
  rcases Finset.mem_insert.mp hy with rfl | hy
  · exact ⟨hx, hr⟩
  · exact hb _ hy

theorem sample_exists (A : Set ℕ) (h : ℕ) {M : ℕ} (hm : 0 < M) :
    ∃ W : Finset ℕ, W.card ≤ M * h ∧ Sample A h M W := by
  classical
  choose B hle hin hfull using fibre A h M
  let W := (Finset.range M).biUnion B
  have sub : ∀ r < M, B r ⊆ W :=
    fun r hr _ hx => Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr hr, hx⟩
  refine ⟨W, ?_, ?_, ?_⟩
  · calc
      W.card ≤ ∑ r ∈ Finset.range M, (B r).card := Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ Finset.range M, h := Finset.sum_le_sum (fun r _ => hle r)
      _ = M * h := by simp
  · intro x hx
    obtain ⟨r, _, hy⟩ := Finset.mem_biUnion.mp hx
    exact (hin r x hy).1
  · intro x hx hout
    have hs := sub (x % M) (Nat.mod_lt x hm)
    exact ⟨_, hs, hfull _ _ hx rfl (fun h => hout (hs h)), fun y hy => (hin _ y hy).2⟩

theorem replace_class {A : Set ℕ} {h M : ℕ} {W : Finset ℕ} (hw : Sample A h M W)
    (s : Finset ℕ) (ha : ∀ a ∈ s, a ∈ A) (hs : s.card ≤ h) :
    ∃ t : Finset ℕ, t ⊆ W ∧ t.card = s.card ∧
      (∑ x ∈ t, x) % M = (∑ x ∈ s, x) % M := by
  by_cases sub : s ⊆ W
  · exact ⟨s, sub, rfl, rfl⟩
  obtain ⟨x, hx, hout⟩ := Finset.not_subset.mp sub
  obtain ⟨B, hb, hB, he⟩ := hw.2 _ (ha x hx) hout
  have small := Finset.card_erase_lt_of_mem hx
  obtain ⟨t, ht, hcard, hsum⟩ := replace_class hw (s.erase x)
    (fun a h => ha a (Finset.mem_of_mem_erase h)) (small.le.trans hs)
  obtain ⟨y, hy, hyt⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show t.card < B.card by omega)
  refine ⟨insert y t, Finset.insert_subset (hb hy) ht, ?_, ?_⟩
  · have := Finset.card_erase_of_mem hx
    rw [Finset.card_insert_of_notMem hyt]
    omega
  · have same := Nat.ModEq.add (show y ≡ x [MOD M] from he y hy)
      (show (∑ a ∈ t, a) ≡ (∑ a ∈ s.erase x, a) [MOD M] from hsum)
    rw [Finset.sum_insert hyt, ← Finset.add_sum_erase s (fun a => a) hx]
    exact same
termination_by s.card

theorem sample_law {A : Set ℕ} {h M : ℕ} {W : Finset ℕ} (hw : Sample A h M W)
    (r : ℕ) : Allows A h M r ↔ Allows (W : Set ℕ) h M r := by
  constructor
  · rintro ⟨n, ⟨s, ha, hc, rfl⟩, hr⟩
    obtain ⟨t, ht, hcard, he⟩ := replace_class hw s ha hc
    exact ⟨_, ⟨t, fun _ h => ht h, hcard.trans_le hc, rfl⟩, he.trans hr⟩
  · rintro ⟨n, ⟨s, ha, hc, he⟩, hr⟩
    exact ⟨n, ⟨s, fun a h => hw.1 _ (ha a h), hc, he⟩, hr⟩

end Erdos338
