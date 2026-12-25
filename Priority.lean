import Intervals
/-! An exact condition on labelled intervals, with the highest collision
decreased as a consequence of a legal move, not an extra input. -/
namespace Erdos338.Trades
open Multiset Filter

theorem separate {a : ℕ} {u : Multiset ℕ} (h : 1 < u.count a) :
    ∃ c, u = pair a + c := by
  have ha : a ∈ u := count_pos.mp (by omega)
  have he : a ∈ u.erase a := count_pos.mp (by rw [count_erase_self]; omega)
  refine ⟨(u.erase a).erase a, ?_⟩
  have t := ((congrArg (fun s => a ::ₘ s) (cons_erase he)).trans (cons_erase ha)).symm
  simpa only [pair, cons_add, zero_add] using t

theorem element_le {m : Multiset ℕ} {x : ℕ} (hx : x ∈ m) : x ≤ m.sum := by
  have he := congrArg Multiset.sum (cons_erase hx)
  rw [sum_cons] at he
  omega

theorem small_total {m : Multiset ℕ} {N : ℕ} (hl : ∀ x ∈ m, x < N) : m.sum ≤ m.card * N := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a m ih =>
    have ha := hl a (mem_cons_self _ _)
    have hm := ih (fun x hx => hl _ (mem_cons_of_mem hx))
    rw [sum_cons,card_cons,Nat.succ_mul]
    omega

theorem large_slot {a N : ℕ} {c : Multiset ℕ} (big : (pair a+c).card * N < (pair a+c).sum) :
    N ≤ a ∨ ∃ x ∈ c, N ≤ x := by
  by_contra! h
  apply big.not_ge
  apply small_total
  intro x hx
  rcases mem_add.mp hx with hp|hc
  · have eq : x = a := by simpa [pair] using hp
    exact eq ▸ h.1
  · exact h.2 _ hc

theorem rule_of_restricted {A : Set ℕ} {h : ℕ} (hr : HasRestrictedOrder A h) : Rule A h := by
  obtain ⟨N,hn⟩ := eventually_atTop.mp hr
  refine ⟨N, ?_⟩
  intro a ha pos c hc hc' high
  have hw : Word A h (pair a+c) := by
    refine ⟨?_, by simp [pair]; omega⟩
    intro x hx
    rcases mem_add.mp hx with hp|hp
    · have eq : x = a := by simpa [pair] using hp
      exact eq.symm ▸ (Set.mem_insert_of_mem _ ha : a ∈ alphabet A)
    · exact hc' _ hp
  have hi : N ≤ (pair a+c).sum := by
    rcases high with high | ⟨x,hx,high⟩
    · exact high.trans (element_le (mem_add.mpr (.inl (by simp [pair]))))
    · exact high.trans (element_le (mem_add.mpr (.inr hx)))
  obtain ⟨S,hs,sz,e⟩ := hn _ hi
  apply accepts hw (pad_word (u:=S.val) (fun x hx => hs x hx) sz) _ pos
  · intro x hx
    by_contra! hdup
    exact pad_unmarked (D:={x : ℕ | 0 < x}) (by simp) h S ⟨x,hx,hdup⟩
  · exact (e.symm.trans (Finset.sum_val _).symm).trans (pad_sum _ _).symm

theorem descend {A : Set ℕ} {h n : ℕ} (hstep :
    ∀ a, 0 < a → ∀ u, Word A h u → u.sum = n → Above u a → 1 < u.count a →
    ∃ v, Word A h v ∧ v.sum = n ∧ Above v a ∧ v.count a < u.count a)
    (hu : ∃ u, Word A h u ∧ u.sum = n) :
    ∃ u, Word A h u ∧ u.sum = n ∧ Above u 0 := by
  classical
  let R (a : ℕ) := ∃ u, Word A h u ∧ u.sum = n ∧ Above u a
  obtain ⟨u,hw,he⟩ := hu
  have ex : ∃ a, R a := by
    refine ⟨n,u,hw,he,?_⟩
    intro x hx
    have hh := count_eq_zero.mpr (show x ∉ u from fun hm =>
      hx.not_ge ((element_le hm).trans he.le))
    omega
  let a := Nat.find ex
  have wa : R a := Nat.find_spec ex
  suffices a = 0 by rwa [this] at wa
  by_contra! hne
  let S (i : ℕ) := ∃ t, Word A h t ∧ t.sum = n ∧ Above t a ∧ t.count a = i
  have es : ∃ i, S i := by
    obtain ⟨t,wt,et,mt⟩ := wa
    exact ⟨_,t,wt,et,mt,rfl⟩
  obtain ⟨t,wt,et,mt,kt⟩ := Nat.find_spec es
  by_cases rep : 1 < t.count a
  · obtain ⟨v,wv,ev,mv,kv⟩ := hstep a (by omega) t wt et mt rep
    have k := Nat.find_min' es (m:=v.count a) ⟨v,wv,ev,mv,rfl⟩
    omega
  · have lower : R (a-1) := by
      refine ⟨t,wt,et,?_⟩
      intro x hx
      rcases eq_or_ne x a with rfl|ne
      · omega
      exact mt x (by omega)
    have le : a ≤ a-1 := Nat.find_min' ex lower
    omega

theorem restricted_of_rule {A : Set ℕ} {h : ℕ}
    (ho : HasOrder A h) (hr : Rule A h) : HasRestrictedOrder A h := by
  obtain ⟨N,hn⟩ := hr
  filter_upwards [ho, eventually_ge_atTop (h*N+1)] with n hu hbig
  obtain ⟨m,ha,hc,he⟩ := hu
  have ex : ∃ u, Word A h u ∧ u.sum = n :=
    ⟨pad h m,pad_word ha hc,(pad_sum _ _).trans he⟩
  have step : ∀ a, 0 < a → ∀ u, Word A h u → u.sum = n → Above u a → 1 < u.count a →
      ∃ v, Word A h v ∧ v.sum = n ∧ Above v a ∧ v.count a < u.count a := by
    intro a ap u wu e mu rep
    obtain ⟨c,rfl⟩ := separate rep
    have ma : a ∈ A :=
      (Set.mem_insert_iff.mp (wu.1 a (by simp [pair]))).resolve_left ap.ne'
    have size : c.card + 2 = h := by
      have := wu.2
      simp [pair] at this
      omega
    have big := large_slot (a:=a) (c:=c) (N:=N) (by rw [wu.2,e]; omega)
    have act := hn a ma ap c size (fun x hx => wu.1 _ (mem_add.mpr (.inr hx))) big
    obtain ⟨v,wv,et,mv,lt⟩ := advance wu mu act
    exact ⟨v,wv,et.trans e,mv,lt⟩
  obtain ⟨u,wu,eu,mu⟩ := descend step ex
  refine repair (low_stable A h n) (m:=u) ⟨wu.1,wu.2.le,eu⟩ ?_
  exact fun x hx => mu x hx.2.1

theorem exact_rule {A : Set ℕ} {h : ℕ} (ho : HasOrder A h) :
    HasRestrictedOrder A h ↔ Rule A h :=
  ⟨rule_of_restricted, restricted_of_rule ho⟩

end Erdos338.Trades
