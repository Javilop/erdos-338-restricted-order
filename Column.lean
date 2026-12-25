import Erdos338.EqOrderObstruction

/-! A uniform test for an increasing sequence of F-sigma sets. All columns
    after the first successful one have a single bound on spurious events. -/
noncomputable section
namespace Erdos338.Rank

open Filter
open scoped Classical

abbrev Tape := ℕ → Bool
abbrev Pieces := ℕ → ℕ → Set Tape

def agree (s : ℕ) (x y : Tape) := ∀ n < s, x n = y n

theorem agree_initial {s t : ℕ} {x y : Tape} (h : agree s x y)
    (ht : t ≤ s) : agree t x y :=
  fun i hi => h i (hi.trans_le ht)

theorem cylinder_open (s : ℕ) (x : Tape) : IsOpen {y : Tape | agree s x y} := by
  have he : {y : Tape | agree s x y} =
      ⋂ n ∈ (Finset.range s : Set ℕ), (fun y : Tape => y n) ⁻¹' {x n} := by
    ext y
    simp [agree, eq_comm]
  rw [he]
  exact Set.Finite.isOpen_biInter (Finset.range s).finite_toSet
    fun n _ => (isOpen_discrete ({x n} : Set Bool)).preimage (continuous_apply n)

theorem continuous_of_agree {β : Type} [TopologicalSpace β] [DiscreteTopology β]
    (f : Tape → β) (s : ℕ) (hf : ∀ x y, agree s x y → f x = f y) :
    Continuous f := by
  rw [continuous_discrete_rng]
  intro b
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  refine ⟨{y : Tape | agree s x y}, ?_, cylinder_open s x, fun _ _ => rfl⟩
  intro y hy
  exact (hf x y hy).symm.trans hx

theorem out_prefix {F : Set Tape} (hc : IsClosed F) {x : Tape} (h : x ∉ F) :
    ∃ s : ℕ, ∀ y ∈ F, ¬ agree s x y := by
  have ho := hc.isOpen_compl
  rw [isOpen_pi_iff] at ho
  obtain ⟨I, u, hu, hs⟩ := ho x h
  refine ⟨I.sup id + 1, ?_⟩
  intro y hy he
  apply (show y ∉ F from hs ?_) hy
  intro i hi
  have hi' : i ∈ I := hi
  have hi'' : i ≤ I.sup id := Finset.le_sup (f := id) hi'
  rw [← he i (by omega)]
  exact (hu i hi').2

def viable (F : Pieces) (x : Tape) (i s l : ℕ) : Prop :=
  s ≤ l ∨ ∃ j ≤ i, ∃ t ≤ l, ∃ y ∈ F j t, agree s x y

theorem has_cost (F : Pieces) (x : Tape) (i s : ℕ) : ∃ l, viable F x i s l :=
  ⟨s, Or.inl le_rfl⟩

def cost (F : Pieces) (x : Tape) (i s : ℕ) : ℕ :=
  Nat.find (has_cost F x i s)

theorem cost_spec (F : Pieces) (x : Tape) (i s : ℕ) :
    viable F x i s (cost F x i s) :=
  Nat.find_spec (has_cost F x i s)

theorem cost_le {F : Pieces} {x : Tape} {i s l : ℕ} (h : viable F x i s l) :
    cost F x i s ≤ l :=
  Nat.find_min' (has_cost F x i s) h

theorem cost_mono (F : Pieces) (x : Tape) (i : ℕ) : Monotone (cost F x i) := by
  intro s t hst
  apply cost_le
  rcases cost_spec F x i t with h | ⟨j, hj, k, hk, y, hy, he⟩
  · exact Or.inl (hst.trans h)
  exact Or.inr ⟨j, hj, k, hk, y, hy, agree_initial he hst⟩

theorem cost_local (F : Pieces) (i s : ℕ) {x y : Tape} (h : agree s x y) :
    cost F x i s = cost F y i s := by
  apply le_antisymm
  · apply cost_le
    rcases cost_spec F y i s with hl | ⟨j,hj,t,ht,z,hz,he⟩
    · exact Or.inl hl
    exact Or.inr ⟨j,hj,t,ht,z,hz,fun k hk => (h k hk).trans (he k hk)⟩
  · apply cost_le
    rcases cost_spec F x i s with hl | ⟨j,hj,t,ht,z,hz,he⟩
    · exact Or.inl hl
    exact Or.inr ⟨j,hj,t,ht,z,hz,fun k hk => (h k hk).symm.trans (he k hk)⟩

def arrived (F : Pieces) (x : Tape) (i : ℕ) : Prop :=
  ∃ j ≤ i, ∃ t, x ∈ F j t

theorem uniform_tail {F : Pieces} {x : Tape} {i : ℕ} (h : arrived F x i) :
    ∃ l, ∀ j ≥ i, ∀ s, cost F x j s ≤ l := by
  obtain ⟨k,hk,l,hl⟩ := h
  exact ⟨l,fun _ hj _ => cost_le (Or.inr ⟨k,hk.trans hj,l,le_rfl,x,hl,fun _ _ => rfl⟩)⟩

theorem finite_uniform {P : ℕ → ℕ → Prop} (n : ℕ)
    (h : ∀ i < n, ∃ m, ∀ s ≥ m, P i s) :
    ∃ m, ∀ i < n, ∀ s ≥ m, P i s := by
  induction n with
  | zero => exact ⟨0,fun _ hi => by omega⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨b,hb⟩ := h n (by omega)
    refine ⟨max a b, ?_⟩
    intro i hi s hs
    by_cases hn : i = n
    · subst i
      exact hb s (by omega)
    exact ha i (by omega) s (by omega)

theorem cost_grows {F : Pieces} (hc : ∀ j t, IsClosed (F j t))
    {x : Tape} {i : ℕ} (h : ¬ arrived F x i) (l : ℕ) :
    ∃ s, l < cost F x i s := by
  have he : ∃ s, ∀ j < i+1, ∀ r ≥ s, ∀ t < l+1, ∀ y ∈ F j t, ¬ agree r x y := by
    apply finite_uniform
    intro j hj
    have hu : ∃ m, ∀ t < l+1, ∀ r ≥ m, ∀ y ∈ F j t, ¬ agree r x y := by
      apply finite_uniform
      intro t _
      obtain ⟨a,ha⟩ := out_prefix (hc j t)
        (show x ∉ F j t from fun hx => h ⟨j, by omega, t, hx⟩)
      exact ⟨a,fun r hr y hy he => ha y hy (agree_initial he hr)⟩
    obtain ⟨m,hm⟩ := hu
    exact ⟨m,fun r hr t ht => hm t ht r hr⟩
  obtain ⟨s,hs⟩ := he
  refine ⟨s+l+1, ?_⟩
  by_contra! hle
  rcases cost_spec F x i (s+l+1) with hb | ⟨j,hj,t,ht,y,hy,hy'⟩
  · omega
  exact hs j (by omega) _ (by omega : s+l+1 ≥ s) t (by omega) y hy hy'

end Erdos338.Rank
