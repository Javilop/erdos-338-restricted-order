import LensTagSlots

/-! Distinct representations with the tags 1, 4 and 13, and the two upper bounds. -/
set_option autoImplicit false
namespace Erdos338.Four.Lens
open Finset
variable {P Q H : ℕ → Prop} {a b d n : ℕ}

private theorem oneTag : 1 ∈ basis P Q H := Or.inl rfl
private theorem fourTag : 4 ∈ basis P Q H := Or.inr (Or.inl rfl)
private theorem lastTag : 13 ∈ basis P Q H := Or.inr (Or.inr (Or.inl rfl))

private theorem pair (ha : a ∈ basis P Q H) (hb : b ∈ basis P Q H)
    (diff : a ≠ b) (eq : a+b = n) : n ∈ resSumset (basis P Q H) 3 := by
  exact ⟨{a,b},by simp [ha,hb],by simp [diff],by rw [sum_pair diff,eq]⟩

private theorem triple (ha : a ∈ basis P Q H) (hb : b ∈ basis P Q H)
    (hd : d ∈ basis P Q H) (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d)
    (eq : a+(b+d) = n) : n ∈ resSumset (basis P Q H) 3 := by
  refine ⟨{a,b,d},by simp [ha,hb,hd],by simp [ab,ad,bd],?_⟩
  rw [sum_insert (show a ∉ ({b,d} : Finset ℕ) by simp [ab,ad]),sum_pair bd,eq]

theorem atP (c : Columns P Q H) {i : ℕ} (hi : 0 < i) (hp : ¬ P i) (hh : ¬ H i) :
    row i ∈ resSumset (basis P Q H) 3 := by
  have mem : 600*i-3 ∈ basis P Q H := by
    by_contra miss
    rw [← (columns c).1] at hp
    exact hp ⟨hi,center_mem hi hh,miss⟩
  exact triple oneTag fourTag mem (by decide) (by omega) (by omega) (by unfold row; omega)

theorem atQ (c : Columns P Q H) {i : ℕ} (hi : 0 < i) (hq : ¬ Q i) (hh : ¬ H i) :
    row i ∈ resSumset (basis P Q H) 3 := by
  have mem : 600*i-12 ∈ basis P Q H := by
    by_contra miss
    rw [← (columns c).2.1] at hq
    exact hq ⟨hi,center_mem hi hh,miss⟩
  exact triple oneTag lastTag mem (by decide) (by omega) (by omega) (by unfold row; omega)

private theorem residues (P Q H : ℕ → Prop) (b : ℕ) (pos : 0 < b) :
    3*b ∈ resSumset (basis P Q H) 3 ∧ 3*b+1 ∈ resSumset (basis P Q H) 3 := by
  by_cases small : b ≤ 8
  · have mem : 3*b ∈ basis P Q H := slot_mem (slot_prefix pos small)
    exact ⟨⟨{3*b},by simp [mem],by simp,by simp⟩,pair mem oneTag (by omega) rfl⟩
  obtain ⟨k,lo,hi,hk⟩ := slot_near P Q H b (by omega)
  have hc := slot_mem hk
  have hd : 3*(b-k) ∈ basis P Q H := slot_mem (slot_prefix (by omega) (by omega))
  exact ⟨pair hc hd (by omega) (by omega),
    triple oneTag hc hd (by omega) (by omega) (by omega) (by omega)⟩

/-- All totals outside the row progression are already distinct sums. -/
theorem row_cases (P Q H : ℕ → Prop) (n : ℕ) :
    n ∈ resSumset (basis P Q H) 3 ∨ ∃ i, n = row i := by
  by_cases h0 : n = 0
  · exact Or.inl ⟨∅,by simp,by simp,by simp [h0]⟩
  by_cases h1 : n = 1
  · have h : 1 ∈ basis P Q H := oneTag
    exact Or.inl ⟨{1},by simp [h],by simp,by simp [h1]⟩
  by_cases h2 : n = 2
  · exact Or.inr ⟨0,h2⟩
  have rep := residues P Q H (n/3) (by omega)
  by_cases r0 : n%3 = 0
  · left
    convert rep.1 using 1
    omega
  by_cases r1 : n%3 = 1
  · left
    convert rep.2 using 1
    omega
  by_cases h5 : n = 5
  · exact Or.inl (pair oneTag fourTag (by decide) (by omega))
  by_cases small : n/3 ≤ 5
  · have hb : slot P Q H (n/3-1) := slot_prefix (by omega) (by omega)
    exact Or.inl (triple oneTag fourTag (slot_mem hb) (by decide) (by omega)
      (by omega) (by omega))
  rcases slot_choice P Q H (n/3) (by omega) with hb | hb | hb | eq
  · exact Or.inl (triple oneTag fourTag (slot_mem hb) (by decide) (by omega)
      (by omega) (by omega))
  · exact Or.inl (triple oneTag lastTag (slot_mem hb) (by decide) (by omega)
      (by omega) (by omega))
  · exact Or.inl (triple fourTag lastTag (slot_mem hb) (by decide) (by omega)
      (by omega) (by omega))
  · exact Or.inr ⟨n/3/200,by unfold row; omega⟩

private theorem row_alternative (c : Columns P Q H) (n : ℕ) :
    n ∈ resSumset (basis P Q H) 3 ∨ ∃ i, n = row i ∧ (i = 0 ∨ P i ∨ H i) := by
  rcases row_cases P Q H n with h|⟨i,rfl⟩
  · exact Or.inl h
  by_cases bad : i = 0 ∨ P i ∨ H i
  · exact Or.inr ⟨i,rfl,bad⟩
  exact Or.inl (atP c (by omega) (by tauto) (by tauto))

theorem ordinary (c : Columns P Q H) (fin : ∃ K, ∀ i, H i → i ≤ K) :
    HasOrder (basis P Q H) 3 := by
  obtain ⟨K,bound⟩ := fin
  apply Filter.eventually_atTop.mpr
  refine ⟨row K + 1,?_⟩
  intro n hn
  rcases row_alternative c n with ⟨s,sub,sz,eq⟩ | ⟨i,rfl,_⟩
  · exact ⟨s.val,fun a ha => sub a ha,sz,(Finset.sum_val _).trans eq⟩
  unfold row at hn ⊢
  have hh : ¬ H i := fun h => (by have := bound i h; omega)
  have h := center_mem (P:=P) (Q:=Q) (by omega) hh
  have one : 1 ∈ basis P Q H := oneTag
  exact ⟨{1,1,600*i},by simp [one,h],by simp,by simp; omega⟩

theorem four (c : Columns P Q H) : HasRestrictedOrder (basis P Q H) 4 := by
  apply Filter.eventually_atTop.mpr
  refine ⟨3,?_⟩
  intro n hn
  rcases row_alternative c n with ⟨s,sub,sz,eq⟩ | ⟨i,rfl,_⟩
  · exact ⟨s,sub,by omega,eq⟩
  unfold row at hn ⊢
  let v := 3*(200*i-3)
  have one : 1 ∈ basis P Q H := oneTag
  have f : 4 ∈ basis P Q H := fourTag
  have six : 6 ∈ basis P Q H := slot_mem (b:=2) (slot_prefix (by decide) (by decide))
  have hv : v ∈ basis P Q H := slot_mem (slot_three (by omega))
  have av : 1 ≠ v := by unfold v; omega
  have bv : 4 ≠ v := by unfold v; omega
  have cv : 6 ≠ v := by unfold v; omega
  refine ⟨{1,4,6,v},by simp [one,f,six,hv],by simp [av,bv,cv],?_⟩
  rw [sum_insert (show 1 ∉ ({4,6,v} : Finset ℕ) by simp [av]),
      sum_insert (show 4 ∉ ({6,v} : Finset ℕ) by simp [bv]),sum_pair cv]
  unfold v
  omega

end Erdos338.Four.Lens
