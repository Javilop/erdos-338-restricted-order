import LensTagRows

/-! The two obstruction arguments for rows and the exact ordinary order. -/
set_option autoImplicit false
namespace Erdos338.Four.Lens
variable {P Q H : ℕ → Prop} {i x y k : ℕ}

private def tag (x : ℕ) : Prop := x = 1 ∨ x = 4 ∨ x = 13

private theorem splitBasis (mem : x ∈ basis P Q H) :
    tag x ∨ ∃ k, slot P Q H k ∧ x = 3*k := by
  rcases mem with e|e|e|h
  · exact Or.inl (Or.inl e)
  · exact Or.inl (Or.inr (Or.inl e))
  · exact Or.inl (Or.inr (Or.inr e))
  · exact Or.inr h

private theorem tagMod (h : tag x) : x%3 = 1 := by
  unfold tag at h
  omega

private theorem smallOrMultiple (mem : x ∈ basis P Q H) :
    x = 1 ∨ x = 4 ∨ x = 13 ∨ x%3 = 0 := by
  rcases mem with e|e|e|⟨b,_,e⟩ <;> omega

/-- A positive row needs at least three terms even with repetitions. -/
private theorem needs_three {s : Multiset ℕ} (hi : 0 < i)
    (sub : ∀ a ∈ s, a ∈ basis P Q H) (total : s.sum = row i) : 3 ≤ s.card := by
  unfold row at total
  by_contra small
  have cases : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
  rcases cases with h0 | h1 | h2
  · rw [Multiset.card_eq_zero.mp h0, Multiset.sum_zero] at total
    omega
  · obtain ⟨a,rfl⟩ := Multiset.card_eq_one.mp h1
    rw [Multiset.sum_singleton] at total
    have := smallOrMultiple (sub a (by simp))
    omega
  · obtain ⟨a,b,rfl⟩ := Multiset.card_eq_two.mp h2
    have ha := smallOrMultiple (sub a (by simp))
    have hb := smallOrMultiple (sub b (by simp))
    simp at total
    omega

private theorem blocked_pair (hx : tag x) (hy : tag y) (hk : slot P Q H k)
    (bad : H i ∨ (P i ∧ Q i ∧ x ≠ y)) (total : x+y+3*k = row i) : False := by
  unfold tag at hx hy
  unfold row at total
  rcases bad with h | ⟨p,q,diff⟩
  · obtain ⟨h0,h1,h2,h4,h5,h8⟩ := hk.2.2.2 i h
    omega
  · obtain ⟨h1,h5⟩ := hk.2.1 i p
    have h4 := hk.2.2.1 i q
    omega

/-- Two distinct tags lose three options at a joint omission.
Three repeated-tag options are also lost at an ordinary hole. -/
private theorem blocked_word {s : Multiset ℕ} (hi : 0 < i)
    (sub : ∀ a ∈ s, a ∈ basis P Q H) (sz : s.card ≤ 3) (total : s.sum = row i)
    (bad : H i ∨ (P i ∧ Q i ∧ s.Nodup)) : False := by
  have need := needs_three hi sub total
  obtain ⟨a,b,d,rfl⟩ := Multiset.card_eq_three.mp (show s.card = 3 by omega)
  simp at total bad
  have mod : (a+b+d)%3 = 2 := by unfold row at total; omega
  rcases splitBasis (sub a (by simp)) with ha | ⟨u,hu,ea⟩
  · have ma := tagMod ha
    rcases splitBasis (sub b (by simp)) with hb | ⟨v,hv,eb⟩
    · have mb := tagMod hb
      rcases splitBasis (sub d (by simp)) with hd | ⟨w,hw,ed⟩
      · have := tagMod hd
        omega
      exact blocked_pair (i:=i) ha hb hw (by tauto) (by omega)
    · rcases splitBasis (sub d (by simp)) with hd | ⟨w,hw,ed⟩
      · exact blocked_pair (i:=i) ha hd hv (by tauto) (by omega)
      omega
  · rcases splitBasis (sub b (by simp)) with hb | ⟨v,hv,eb⟩
    · have mb := tagMod hb
      rcases splitBasis (sub d (by simp)) with hd | ⟨w,hw,ed⟩
      · exact blocked_pair (i:=i) hb hd hu (by tauto) (by omega)
      omega
    · rcases splitBasis (sub d (by simp)) with hd | ⟨w,hw,ed⟩
      · have := tagMod hd
        omega
      omega

theorem fails (c : Columns P Q H) {i : ℕ} (p : P i) (q : Q i) :
    row i ∉ resSumset (basis P Q H) 3 := by
  rintro ⟨s,sub,sz,total⟩
  have hi := Nat.pos_of_ne_zero (show i ≠ 0 from fun eq => c.p0 (eq ▸ p))
  exact blocked_word (P:=P) (Q:=Q) (H:=H) (s:=s.val) hi (fun a ha => sub a ha)
    sz ((Finset.sum_val _).trans total) (Or.inr ⟨p,q,s.nodup⟩)

theorem route (c : Columns P Q H) {n : ℕ} (h : collision (basis P Q H) 3 n) :
    n ∈ resSumset (basis P Q H) 3 ∨ ∃ i, (i=0 ∨ P i) ∧ n=row i := by
  rcases row_cases P Q H n with good | ⟨i,rfl⟩
  · exact Or.inl good
  by_cases zero : i = 0
  · exact Or.inr ⟨i,Or.inl zero,rfl⟩
  by_cases p : P i
  · exact Or.inr ⟨i,Or.inr p,rfl⟩
  have hi := Nat.pos_of_ne_zero zero
  left
  apply atP c hi p
  intro hole
  obtain ⟨s,sub,sz,_,total⟩ := h
  exact blocked_word (P:=P) (Q:=Q) (H:=H) (s:=s) hi (fun a ha => (sub a ha).1)
    sz total (Or.inl hole)

theorem least (c : Columns P Q H) (fin : ∃ K, ∀ i, H i → i ≤ K) :
    basisOrder (basis P Q H) = 3 := by
  have up : basisOrder (basis P Q H) ≤ ((3 : ℕ) : ℕ∞) :=
    basisOrder_le (ordinary c fin)
  have dn : ((3 : ℕ) : ℕ∞) ≤ basisOrder (basis P Q H) := by
    refine le_iInf fun t => le_iInf fun h => ENat.natCast_le_natCast.mpr ?_
    obtain ⟨N,tail⟩ := Filter.eventually_atTop.mp h
    obtain ⟨s,sub,sz,total⟩ := tail (row (N+1)) (by unfold row; omega)
    exact (needs_three (by omega) sub total).trans sz
  simpa using le_antisymm up dn

/-- A marked ordinary hole also excludes all distinct representations. -/
theorem hole_bad (c : Columns P Q H) {i : ℕ} (h : H i) :
    row i ∉ resSumset (basis P Q H) 3 := by
  rintro ⟨s,sub,sz,total⟩
  have hi := Nat.pos_of_ne_zero (show i ≠ 0 from fun eq => c.h0 (eq ▸ h))
  exact blocked_word (P:=P) (Q:=Q) (H:=H) (s:=s.val) hi (fun a ha => sub a ha)
    sz ((Finset.sum_val _).trans total) (Or.inl h)

end Erdos338.Four.Lens
