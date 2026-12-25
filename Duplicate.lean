import LexExcess

/-!
Select the unique minimum in a finite fiber. Deleting any one copy of a
repeated positive label preserves optimality. No condition on singletons is used.
-/
namespace Erdos338.Trades
open Multiset

def Best (A : Set ℕ) (h : ℕ) (u : Multiset ℕ) : Prop :=
  ∀ v, Word A h v → v.sum = u.sum → ¬ Better v u

theorem finite_best (S : Finset (Multiset ℕ)) (hs : S.Nonempty) :
    ∃ u ∈ S, ∀ v ∈ S, ¬ Better v u := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at hs
  | @insert a S _ ih =>
    by_cases h : S.Nonempty
    · obtain ⟨u,hu,hb⟩ := ih h
      by_cases good : Better a u
      · refine ⟨a,Finset.mem_insert_self _ _,?_⟩
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl|inS
        · exact better_irrefl _
        · exact fun g => hb _ inS (better_trans g good)
      · refine ⟨u,Finset.mem_insert_of_mem hu,?_⟩
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | inS
        · exact good
        · exact hb _ inS
    · refine ⟨a,Finset.mem_insert_self _ _,?_⟩
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl|inS
      · exact better_irrefl _
      · exact (h ⟨v,inS⟩).elim

theorem best_exists {A : Set ℕ} {h : ℕ} {m : Multiset ℕ} (hw : Word A h m) :
    ∃ u, Word A h u ∧ u.sum = m.sum ∧ Best A h u := by
  classical
  let S := (box h m.sum).filter (fun u => Word A h u ∧ u.sum = m.sum)
  have incl (u : Multiset ℕ) (hu : Word A h u) (e : u.sum = m.sum) : u ∈ S :=
    Finset.mem_filter.mpr ⟨mem_box hu.2.le e.le,hu,e⟩
  obtain ⟨u,hu,hb⟩ := finite_best S ⟨m,incl _ hw rfl⟩
  obtain ⟨wu,e⟩ := (Finset.mem_filter.mp hu).2
  exact ⟨u,wu,e,fun v hv he => hb v (incl _ hv (he.trans e))⟩

theorem best_unique {A : Set ℕ} {h : ℕ} {u v : Multiset ℕ}
    (hu : Word A h u) (hv : Word A h v) (bu : Best A h u) (bv : Best A h v)
    (e : u.sum = v.sum) : u = v := by
  by_contra ne
  exact (better_total ne).elim (bv _ hu e) (bu _ hv e.symm)

theorem duplicate_le {a x : ℕ} {u v : Multiset ℕ} (ha : a ∈ u)
    (hx : excess v x ≤ excess u x) :
    excess (a ::ₘ v) x ≤ excess (a ::ₘ u) x := by
  by_cases e : x = a
  · subst x
    have := count_pos.mpr ha
    by_cases hz : a = 0
    · simp [excess,hz]
    · simp only [excess,count_cons_self,ite_eq_right hz] at hx ⊢
      omega
  · simpa only [excess,count_cons_of_ne e] using hx

theorem duplicate_lt {a x : ℕ} {u v : Multiset ℕ} (ha : a ∈ u)
    (hx : excess v x < excess u x) :
    excess (a ::ₘ v) x < excess (a ::ₘ u) x := by
  by_cases e : x = a
  · subst x
    have := count_pos.mpr ha
    by_cases hz : a = 0
    · simp [excess,hz] at hx ⊢
    · simp only [excess,count_cons_self,ite_eq_right hz] at hx ⊢
      omega
  · simpa only [excess,count_cons_of_ne e] using hx

theorem duplicate {a : ℕ} {u v : Multiset ℕ} (ha : a ∈ u) (h : Better v u) :
    Better (a ::ₘ v) (a ::ₘ u) := by
  rcases h with ⟨x,hx,he⟩|⟨he,hc⟩
  · exact .inl ⟨x,duplicate_lt ha hx,fun y hy => duplicate_le ha (he y hy)⟩
  have le (y : ℕ) := duplicate_le (x:=y) (v:=v) ha (congrFun he y).le
  by_cases eq : excess (a ::ₘ v) = excess (a ::ₘ u)
  · obtain ⟨x,hx,hb⟩ := hc
    refine .inr ⟨eq,x,?_,?_⟩
    · simp only [counts,count_cons] at hx ⊢
      omega
    · intro y hy
      have := hb y hy
      simp only [counts,count_cons] at this ⊢
      omega
  · obtain ⟨x,hx,_⟩ := first_difference (excess_bound _ _) eq
    exact .inl ⟨x,lt_of_le_of_ne (le x) hx,fun y _ => le y⟩

theorem delete_duplicate {A : Set ℕ} {h a : ℕ} {w : Multiset ℕ}
    (ha : a ∈ w) (ma : a ∈ alphabet A) (b : Best A (h+1) (a ::ₘ w)) : Best A h w := by
  intro v hv e g
  apply b (a ::ₘ v) _ (by simp [e]) (duplicate ha g)
  refine ⟨?_,by rw [card_cons,hv.2]⟩
  intro x hx
  rcases mem_cons.mp hx with rfl|hx
  · exact ma
  · exact hv.1 x hx

end Erdos338.Trades
