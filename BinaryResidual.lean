import BinaryTernary
import BinaryEleven
import BinaryFails
import BinaryExit

/-! Reduction of the binary table to the two odd-target questions at level 40. -/
namespace Erdos338.Binary
open Filter
set_option autoImplicit false

theorem even_ten (n : ℕ) (large : 8 ≤ n) (ev : 2 ∣ n) :
    RepresentsTwo 1 0 10 n ∧ RepresentsTwo 2 0 5 n := by
  obtain ⟨k,rfl⟩ := ev
  obtain ⟨x,y,z,w,h⟩ := five_f k (by omega)
  rw [Nat.cast_mul, Nat.cast_ofNat, ← h]
  exact ⟨⟨x+z,y,x-z,w,by unfold value; ring⟩,⟨x,y+w,z,y-w,by unfold value; ring⟩⟩

variable {a b c : ℤ}

private theorem lower_ordinary (V : Set ℕ) (high : 3 ≤ restrictedOrder V) :
    2 ≤ basisOrder V := by
  refine le_iInf fun t => le_iInf fun ht => ENat.natCast_le_natCast.mpr ?_
  by_contra! h
  have hr : HasRestrictedOrder V 1 := by
    filter_upwards [ht, eventually_ge_atTop (1 : ℕ)] with n hn hpos
    obtain ⟨s,hs,hc,he⟩ := hn
    have hc1 : s.card = 1 := by
      by_contra no
      have z := Multiset.card_eq_zero.mp (show s.card = 0 by omega)
      simp [z] at he
      omega
    obtain ⟨v,rfl⟩ := Multiset.card_eq_one.mp hc1
    refine ⟨{v},?_,by simp,?_⟩
    · simpa using hs
    · simpa using he
  have lim : restrictedOrder V ≤ 1 := iInf_le_of_le 1 (iInf_le_of_le hr (by decide))
  exact (by decide : ¬ (3 : ℕ∞) ≤ 1) (high.trans lim)

private theorem ordinary_from_two (r : Reduced a b c)
    (cov : ∀ᶠ n : ℕ in atTop, RepresentsTwo a b c n) :
    basisOrder (values a b c) ≤ 2 := by
  have nn (x y : ℤ) : 0 ≤ value a b c x y := by
    have h := box_bound r x y
    have ha := r.1
    have hc := ha.trans_le r.2.2.2
    nlinarith only [h, mul_nonneg ha.le (sq_nonneg x), mul_nonneg hc.le (sq_nonneg y)]
  have ho : HasOrder (values a b c) 2 := by
    filter_upwards [cov] with n hn
    obtain ⟨x,y,z,w,he⟩ := hn
    let i := (value a b c x y).toNat
    let j := (value a b c z w).toNat
    have hi : value a b c x y = i := (Int.toNat_of_nonneg (nn x y)).symm
    have hj : value a b c z w = j := (Int.toNat_of_nonneg (nn z w)).symm
    have tot : i+j = n := by omega
    rcases Nat.eq_zero_or_pos i with ei|pi <;> rcases Nat.eq_zero_or_pos j with ej|pj
    · exact ⟨0,by simp,by simp,by simp; omega⟩
    · exact ⟨{j},by simpa using (show j ∈ values a b c from ⟨pj,z,w,hj⟩),
        by simp,by simp; omega⟩
    · exact ⟨{i},by simpa using (show i ∈ values a b c from ⟨pi,x,y,hi⟩),
        by simp,by simp; omega⟩
    · refine ⟨i ::ₘ {j},?_,by simp,by simpa using tot⟩
      intro k hk
      simp only [Multiset.mem_cons,Multiset.mem_singleton] at hk
      rcases hk with rfl|rfl
      · exact ⟨pi,x,y,hi⟩
      · exact ⟨pj,z,w,hj⟩
  exact iInf_le_of_le 2 (iInf_le_of_le ho (by decide))

theorem seven_of_cover (r : Reduced a b c) (pr : Primitive a b c)
    (h7 : (a,b,c) ∈ seven) (cov : ∀ᶠ n : ℕ in atTop, RepresentsTwo a b c n) :
    (basisOrder (values a b c), restrictedOrder (values a b c)) = (2,3) := by
  have pos : Positive a b c := by
    obtain ⟨ha,hb,hba,hac⟩ := r
    exact ⟨ha, by nlinarith⟩
  have nd : ¬32 ∣ 4*a*c-b^2 := by
    simp only [seven,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h7
    rcases h7 with h|h|h|h|h|h|h <;> obtain ⟨rfl,rfl,rfl⟩ := h <;> norm_num
  have lo := lower_seven h7
  exact Prod.ext (le_antisymm (ordinary_from_two r cov) (lower_ordinary _ lo))
    (le_antisymm (upper_three pos pr nd) lo)

private theorem first_five (h7 : (a,b,c) ∈ seven)
    (hx : (a,b,c) ≠ (1,0,10)) (hy : (a,b,c) ≠ (2,0,5)) :
    ∀ᶠ n : ℕ in atTop, RepresentsTwo a b c n := by
  filter_upwards [eventually_ge_atTop (4 : ℕ)] with n hn
  simp only [seven,List.mem_cons,List.not_mem_nil,or_false] at h7
  rcases h7 with h|h|h|h|h|h|h
  all_goals try exact (hx h).elim
  all_goals try exact (hy h).elim
  all_goals simp only [Prod.mk.injEq] at h
  all_goals obtain ⟨rfl,rfl,rfl⟩ := h
  · exact Eisen.universal (u := 1) (.inl rfl) n
  · exact Eisen.universal103 n
  · exact Eisen.universal (u := 3) (.inr rfl) n
  · exact five_f n hn
  · exact five_g n hn

theorem classification_outside_two (a b c : ℤ)
    (r : Reduced a b c) (pr : Primitive a b c)
    (hx : (a,b,c) ≠ (1,0,10)) (hy : (a,b,c) ≠ (2,0,5)) :
    (basisOrder (values a b c), restrictedOrder (values a b c)) = table a b c := by
  by_cases h : (a,b,c) ∈ seven
  · rw [table, ite_eq_left h]
    exact seven_of_cover r pr h (first_five h hx hy)
  exact classification_outside_seven a b c r pr h

def OddCovers : Prop :=
  ∀ᶠ n : ℕ in atTop, Odd n → RepresentsTwo 1 0 10 n ∧ RepresentsTwo 2 0 5 n

theorem classification_iff_odd : Classification ↔ OddCovers := by
  constructor
  · intro h
    have order (a b c : ℤ) (r : Reduced a b c) (pr : Primitive a b c)
        (s : (a,b,c) ∈ seven) : ∀ᶠ n : ℕ in atTop, RepresentsTwo a b c n := by
      have e := h a b c r pr
      rw [table, ite_eq_left s, Prod.mk.injEq] at e
      by_contra g
      have high : 3 ≤ basisOrder (values a b c) := by
        refine le_iInf fun t => le_iInf fun ht => ENat.natCast_le_natCast.mpr ?_
        by_contra! e'
        exact g (cover_two (by omega) ht)
      rw [e.1] at high
      exact (by decide : ¬ (3 : ℕ∞) ≤ 2) high
    have p : Primitive 2 0 5 := by
      intro d pos x _ y
      have one : d ∣ 1 := by convert dvd_sub y (dvd_mul_of_dvd_right x 2) using 1; decide
      have := Int.le_of_dvd (by decide : (0 : ℤ) < 1) one
      omega
    exact ((order 1 0 10 (by unfold Reduced; decide) (primitive_one _ _) (by decide +kernel)).and
      (order 2 0 5 (by unfold Reduced; decide) p (by decide +kernel))).mono (fun _ z _ => z)
  intro h a b c r p
  have two : ∀ᶠ n : ℕ in atTop, RepresentsTwo 1 0 10 n ∧ RepresentsTwo 2 0 5 n := by
    filter_upwards [h,eventually_ge_atTop (8 : ℕ)] with n hn large
    rcases Nat.even_or_odd n with e|e
    · exact even_ten n large (even_iff_two_dvd.mp e)
    · exact hn e
  by_cases x : (a,b,c) = (1,0,10)
  · simp only [Prod.mk.injEq] at x
    obtain ⟨rfl,rfl,rfl⟩ := x
    have h7 : ((1,0,10) : ℤ × ℤ × ℤ) ∈ seven := by decide +kernel
    rw [table,ite_eq_left h7]
    exact seven_of_cover r p h7 (two.mono fun _ z => z.1)
  by_cases y : (a,b,c) = (2,0,5)
  · simp only [Prod.mk.injEq] at y
    obtain ⟨rfl,rfl,rfl⟩ := y
    have h7 : ((2,0,5) : ℤ × ℤ × ℤ) ∈ seven := by decide +kernel
    rw [table,ite_eq_left h7]
    exact seven_of_cover r p h7 (two.mono fun _ z => z.2)
  exact classification_outside_two a b c r p x y

theorem prefix_odd (h : OddCovers) {V : Set ℕ} (f : Family V) :
    basisOrder V ≠ restrictedOrder V ↔ initial V 11 ∈ rows :=
  prefix_iff (classification_iff_odd.mpr h) f

end Erdos338.Binary
