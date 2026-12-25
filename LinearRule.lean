import Optimal

/-! A linear number of incidences reach the last degree. All top-degree
    tests are first-kind arrows at the chosen vertex. -/
namespace Erdos338.Trades
open Multiset Filter

def LinearRule (A : Set ℕ) (h : ℕ) : Prop :=
  ∃ N : ℕ, ∀ a ∈ A, 0 < a → ∀ c : Multiset ℕ, c.card + 2 = h →
    (∀ x ∈ c, x ∈ alphabet A) → (N ≤ a ∨ ∃ x ∈ c, N ≤ x) →
    Retain A (h-1) (a ::ₘ c) → Above (pair a + c) a →
    Forced A a c → Covers A h a c

theorem highest {u : Multiset ℕ} (hm : ¬Above u 0) :
    ∃ a : ℕ, 0 < a ∧ 1 < u.count a ∧ Above u a := by
  unfold Above at hm
  push Not at hm
  obtain ⟨x,hx,hxx⟩ := hm
  have g : Earlier (excess 0) (excess u) := by
    refine ⟨x,?_,?_⟩
    · simp [excess,hx.ne']
      omega
    · intro y _
      simp [excess]
  obtain ⟨a,ha,hh⟩ := first_strict (excess_bound _ _) g
  have ap : a ≠ 0 := by rintro rfl; simp [excess] at ha
  have a0 := Nat.pos_of_ne_zero ap
  simp only [excess,ite_eq_right ap,count_zero] at ha
  refine ⟨a,a0,by omega,?_⟩
  intro b hb
  have e := hh b hb
  simp only [excess,ite_eq_right (a0.trans hb).ne',count_zero] at e
  omega

theorem subretained {A : Set ℕ} {h a : ℕ} {c : Multiset ℕ}
    (hu : Word A h (pair a+c)) (r : Retain A h (pair a+c)) :
    Word A (h-1) (a ::ₘ c) ∧ Retain A (h-1) (a ::ₘ c) := by
  have b := (retain_best hu).mp r
  simp only [pair,cons_add,zero_add] at b hu
  have he := hu.2
  simp only [card_cons] at he
  have hw : Word A (h-1) (a ::ₘ c) :=
    ⟨fun x hx => hu.1 _ (mem_cons_of_mem hx), by rw [card_cons]; omega⟩
  refine ⟨hw,(retain_best hw).mpr ?_⟩
  have ha := hu.1 a (mem_cons_self _ _)
  apply delete_duplicate (mem_cons_self _ _) ha
  rw [show h-1+1 = h by omega]
  exact b

theorem no_cover {A : Set ℕ} {h a : ℕ} {c : Multiset ℕ}
    (ap : 0 < a) (r : Retain A h (pair a+c)) : ¬Covers A h a c := by
  rintro ⟨p,q,hp,pa,pl,veto⟩
  apply r _ _ hp (req.mp pl)
  refine .inl ⟨a,pa,ap,?_,?_⟩
  · rw [count_add,pair_count]
    omega
  · intro x hx ax
    obtain ⟨one,avoid⟩ := veto x hx ax
    exact ⟨one,by simp [pair,ax.ne',avoid]⟩

theorem forced_of_fail {A : Set ℕ} {h a : ℕ} {c : Multiset ℕ}
    (ha : a ∈ A) (size : c.card + 2 = h) (fail : ¬Covers A h a c) :
    Forced A a c := by
  intro x y he
  by_contra hn
  exact fail (endpoint ha size he hn)

theorem linear_exact {A : Set ℕ} {h : ℕ} (ho : HasOrder A h) :
    HasRestrictedOrder A h ↔ LinearRule A h := by
  constructor
  · intro hr
    obtain ⟨N,hn⟩ := rule_of_restricted hr
    exact ⟨N,fun a ha ap c hc hC large _ _ _ => hn a ha ap c hc hC large⟩
  rintro ⟨N,hn⟩
  filter_upwards [ho,eventually_ge_atTop (h*N+1)] with n hu hbig
  obtain ⟨m,ha,hc,he⟩ := hu
  obtain ⟨u,wu,eu,bu⟩ := best_exists (pad_word ha hc)
  have e := eu.trans ((pad_sum h m).trans he)
  have r := (retain_best wu).mpr bu
  have distinct : Above u 0 := by
    by_contra bad
    obtain ⟨a,ap,rep,hi⟩ := highest bad
    obtain ⟨c,rfl⟩ := separate rep
    have ma : a ∈ A :=
      (Set.mem_insert_iff.mp (wu.1 a (by simp [pair]))).resolve_left ap.ne'
    have size : c.card + 2 = h := by
      have := wu.2
      simp [pair] at this
      omega
    have big := large_slot (a:=a) (c:=c) (N:=N) (by rw [wu.2,e]; omega)
    have fail := no_cover ap r
    exact fail (hn a ma ap c size (fun x hx => wu.1 _ (mem_add.mpr (.inr hx))) big
      (subretained wu r).2 hi (forced_of_fail ma size fail))
  refine repair (low_stable A h n) (m:=u) ⟨wu.1,wu.2.le,e⟩ ?_
  exact fun x hx => distinct x hx.2.1

def linear_answer (A : Set ℕ) : Prop :=
  ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧ LinearRule A h

theorem linear_eq_order (A : Set ℕ) (ho : ∃ h, HasOrder A h) :
    restrictedOrder A = basisOrder A ↔ linear_answer A := by
  rw [eq_order A ho]
  constructor
  · rintro ⟨h,hh,lo,t⟩
    exact ⟨h,hh,lo,(linear_exact hh).mp ((sparse_exact hh).mpr t)⟩
  · rintro ⟨h,hh,lo,t⟩
    exact ⟨h,hh,lo,(sparse_exact hh).mp ((linear_exact hh).mpr t)⟩

end Erdos338.Trades
