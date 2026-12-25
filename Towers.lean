import Cone

/-! The obstruction is visible directly to the primitive interval criterion.
It persists under *all* deletions and all additions inside the 2-adic cone. -/
namespace Erdos338.Shadow
open Multiset Erdos338.Trades Filter

theorem sum_count {u : Multiset ℕ} {a : ℕ} (ha : 0 < a)
    (hu : ∀ x ∈ u, x = 0 ∨ x = a) : u.sum = u.count a * a := by
  induction u using Multiset.induction_on with
  | empty => simp
  | @cons x u ih =>
    have ex := hu x (mem_cons_self _ _)
    have h := ih (fun y hy => hu _ (mem_cons_of_mem hy))
    rw [sum_cons, h]
    rcases ex with rfl | rfl
    · simp [Nat.ne_of_gt ha]
    · simp [Nat.add_mul, Nat.add_comm]

/-- Every length-four word at the displayed scale contains exactly two
    copies of that scale. -/
theorem forced_count {A : Set ℕ} {u : Multiset ℕ} (hi : ∀ a ∈ A, Cone a)
    (w : Word A 4 u) (k : ℕ) (s : u.sum = 2*4^k) : u.count (4^k) = 2 := by
  have hp : 0 < (4:ℕ)^k := Nat.pow_pos (by decide)
  exact Nat.eq_of_mul_eq_mul_right hp
    ((sum_count hp (forced_value hi w k s)).symm.trans s)

theorem no_trade {A : Set ℕ} (hi : ∀ a ∈ A, Cone a)
    (k : ℕ) (hk : 4^k ∈ A) : ¬Covers A 4 (4^k) (pair 0) := by
  have hp : 0 < (4:ℕ)^k := Nat.pow_pos (by decide)
  have w : Word A 4 (pair (4^k) + pair 0) := by
    refine ⟨?_, by simp [pair]⟩
    intro x hx
    rcases (show x = 4^k ∨ x = 0 by simp [pair] at hx; tauto) with rfl|rfl
    · exact Set.mem_insert_of_mem _ hk
    · exact Set.mem_insert _ _
  have s : (pair (4^k) + pair 0).sum = 2*4^k := by simp [pair,two_mul]
  have ah : Above (pair (4^k) + pair 0) (4^k) := by
    intro x hx
    rw [count_add,pair_other hx.ne',pair_other (hp.trans hx).ne']
    decide
  intro hv
  obtain ⟨v,vw,vs,_,hlt⟩ := advance w ah hv
  rw [forced_count hi vw k (vs.trans s),forced_count hi w k s] at hlt
  exact Nat.lt_irrefl _ hlt

theorem scale_bound (k : ℕ) : k < 4^k := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ]; omega

/-- All sufficiently high powers of four are compulsory. -/
theorem forced_scales {A : Set ℕ} (hi : ∀ a ∈ A, Cone a) (ho : HasOrder A 4) :
    ∀ᶠ k : ℕ in atTop, 4^k ∈ A := by
  obtain ⟨N,hn⟩ := eventually_atTop.mp ho
  refine eventually_atTop.mpr ⟨N, fun k hk => ?_⟩
  have hp := scale_bound k
  obtain ⟨u,hu,hc,e⟩ := hn (2*4^k) (by omega)
  have w := pad_word hu hc
  have co := forced_count hi w k ((pad_sum ..).trans e)
  have hm := w.1 _ (count_pos.mp (by rw [co]; decide : 0 < (pad 4 u).count (4^k)))
  exact (Set.mem_insert_iff.mp hm).resolve_left (by omega)

/-- Failure of the interval criterion at an unbounded family of vertices. -/
theorem rules_fail {A : Set ℕ} (hi : ∀ a ∈ A, Cone a) (ho : HasOrder A 4) :
    ¬Rule A 4 := by
  rintro ⟨N,hr⟩
  obtain ⟨M,hm⟩ := eventually_atTop.mp (forced_scales hi ho)
  let k := N + M
  have hk := hm k (by unfold k; omega)
  have hp := scale_bound k
  apply no_trade hi k hk
  apply hr _ hk (by omega) _ (by simp [pair]) _ (.inl (by unfold k at *; omega))
  intro x hx
  have : x = 0 := by simpa [pair] using hx
  exact this.symm ▸ (Set.mem_insert 0 A : 0 ∈ alphabet A)

theorem not_four {A : Set ℕ} (hi : ∀ a ∈ A, Cone a) : ¬HasRestrictedOrder A 4 :=
  fun hr => rules_fail hi (order_of_restricted hr) (rule_of_restricted hr)

theorem high_order {A : Set ℕ} (hi : ∀ a ∈ A, Cone a) : (4 : ℕ∞) < restrictedOrder A :=
  lt_of_not_ge fun hl => not_four hi (attained_restricted (h:=4) hl)

end Erdos338.Shadow
