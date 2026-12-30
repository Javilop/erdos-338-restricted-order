import ShiftData

/-!
The six residues used for the nonspecial rows.  We check the table
for the multiplier and the target modulo 17, then lift just one
summand.  Equality between the two residues is harmless.
-/
set_option autoImplicit false
namespace Erdos338.Four.Pair.Shift

private def R (b r : ℕ) : Prop :=
  r = (b*4)%17 ∨ r = (b*6)%17 ∨ r = (b*9)%17 ∨
  r = (b*10)%17 ∨ r = (b*12)%17 ∨ r = (b*14)%17

private instance decR (b r : ℕ) : Decidable (R b r) := by
  unfold R
  infer_instance

set_option maxHeartbeats 1200000 in
private theorem cover : ∀ b r : Fin 17, 0 < b.val → r.val ≠ 0 →
    ∃ j : Fin 17, 0 < j.val ∧ R b.val j.val ∧ R b.val ((r.val+17-j.val)%17) := by
  decide +kernel

private theorem avoid : ∀ b r : Fin 17, 0 < b.val → R b.val r.val →
    r.val ≠ 0 ∧ r.val ≠ b.val ∧ r.val + b.val ≠ 17 ∧ ¬ R b.val (17-r.val) := by
  decide +kernel

variable {b n m : ℕ}

theorem fill_pair (hb : 0 < b) (bb : b < 17) (hn : 51 ≤ n) (hz : n%17 ≠ 0) :
    pairs (Fill b) n := by
  obtain ⟨j,hj,h1,h2⟩ := cover ⟨b,bb⟩ ⟨n%17,by omega⟩ hb hz
  change R b j.val at h1
  change R b ((n%17+17-j.val)%17) at h2
  have lt := j.isLt
  have pos : 0 < j.val := hj
  refine ⟨j.val,n-j.val,⟨pos,?_⟩,⟨by omega,?_⟩,by omega,by omega⟩
  · change R b (j.val%17)
    rw [Nat.mod_eq_of_lt lt]
    exact h1
  · change R b ((n-j.val)%17)
    rw [show (n-j.val)%17 = (n%17+17-j.val)%17 by omega]
    exact h2

private theorem avoid_at (hb : 0 < b) (bb : b < 17) (hn : Fill b n) :
    n%17 ≠ 0 ∧ n%17 ≠ b ∧ n%17 + b ≠ 17 ∧ ¬ R b (17-n%17) :=
  avoid ⟨b,bb⟩ ⟨n%17,by omega⟩ hb hn.2

theorem fill_nonzero (hb : 0 < b) (bb : b < 17) (hn : Fill b n) : n%17 ≠ 0 :=
  (avoid_at hb bb hn).1

theorem fill_avoids (hb : 0 < b) (bb : b < 17) (hn : Fill b n)
    (hm : Fill b m ∨ m%17 = b ∨ m%17 + b = 17 ∨ m%17 = 0) : (n+m)%17 ≠ 0 := by
  obtain ⟨ne,nb,ns,no⟩ := avoid_at hb bb hn
  intro eq
  rcases hm with hm|hm|hm|hm
  · apply no
    rw [show 17-n%17 = m%17 by omega]
    exact hm.2
  all_goals omega

theorem fill_small (hb : 0 < b) (bb : b < 17) : ∃ n, 0 < n ∧ n < 17 ∧ Fill b n := by
  have pos : 0 < (b*4)%17 := by
    have test : ∀ i : Fin 17, 0 < i.val → 0 < (i.val*4)%17 := by decide +kernel
    exact test ⟨b,bb⟩ hb
  exact ⟨(b*4)%17,pos,by omega,pos,Or.inl (Nat.mod_mod _ _)⟩

theorem fill_zero (hn : 0 < n) (hz : n%17 = 0) : Fill 0 n :=
  ⟨hn,Or.inl hz⟩

end Erdos338.Four.Pair.Shift
