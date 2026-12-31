import LensMarks

/-! Six-term uniqueness preserves the parity of the multiplicity of
the largest address when two copies of another address are added. -/
set_option autoImplicit false
namespace Erdos338.Four.Lens

variable {P H : ℕ → Prop}

private theorem odd_last (u : uniqueSix P) {x y z t p a b c d q : ℕ}
    (hx : label P x) (hy : label P y) (hz : label P z) (ht : label P t) (hp : label P p)
    (ha : label P a) (hb : label P b) (hc : label P c) (hd : label P d) (hq : label P q)
    (xy : x < y) (yz : y < z) (zt : z < t)
    (eq : x+y+z+t+p+p = a+b+c+d+q+q) : [a,b,c,d].count t % 2 = 1 := by
  have same := u [x,y,z,t,p,p] [a,b,c,d,q,q] (by simp) (by simp)
    (by simp [hx,hy,hz,ht,hp]) (by simp [ha,hb,hc,hd,hq])
    (by simp only [Multiset.sum_coe, List.sum_cons, List.sum_nil]; omega)
  have counts := congrArg (Multiset.count t) same
  rw [Multiset.coe_count, Multiset.coe_count] at counts
  change ([x,y,z,t] ++ [p,p]).count t = ([a,b,c,d] ++ [q,q]).count t at counts
  have single : [x,y,z,t].count t = 1 := by
    simp [show x ≠ t by omega, show y ≠ t by omega, zt.ne]
  have twice (v : ℕ) : [v,v].count t = 2 * [v].count t := by
    simp only [List.count_cons, List.count_nil]
    omega
  rw [List.count_append, List.count_append, single, twice, twice] at counts
  omega

theorem safe_of_six (u : uniqueSix P) : safe P := by
  intro x y z t hx hy hz ht xy yz zt a b ha hb eq
  have zero : label P 0 := Or.inl rfl
  have odd := odd_last u hx (Or.inr hy) (Or.inr hz) (Or.inr ht) zero
    ha ha hb hb zero xy yz zt (by omega)
  simp only [List.count_cons, List.count_nil] at odd
  omega

private def lastAt (P : ℕ → Prop) (h t : ℕ) : Prop :=
  ∃ x y z p, label P x ∧ label P y ∧ label P z ∧ label P t ∧ label P p ∧
    x < y ∧ y < z ∧ z < t ∧ 2*(h+p) = x+y+z+t

/-- Two increasing quartets using the same marker cannot have different maxima. -/
private theorem bound_at (u : uniqueSix P) (h : ℕ) :
    ∃ K : ℕ, ∀ t, lastAt P h t → t ≤ K := by
  by_cases exists_top : ∃ d, lastAt P h d
  · obtain ⟨d,a,b,c,q,ha,hb,hc,hd,hq,ab,bc,cd,first⟩ := exists_top
    refine ⟨d, ?_⟩
    rintro t ⟨x,y,z,p,hx,hy,hz,ht,hp,xy,yz,zt,second⟩
    by_contra bigger
    have odd := odd_last u hx hy hz ht hq ha hb hc hd hp xy yz zt (by omega)
    have absent : [a,b,c,d].count t = 0 := List.count_eq_zero.mpr (by simp; omega)
    omega
  · exact ⟨0, fun t top => (exists_top ⟨t, top⟩).elim⟩

theorem mix_bound (u : uniqueSix P) (fin : ∃ K, ∀ i, H i → i ≤ K) :
    ∃ K, ∀ x y z t, label P x → label P y → label P z → label P t →
      x < y → y < z → z < t → doubleMix P H (x+y+z+t) → t ≤ K := by
  obtain ⟨N, bound⟩ := fin
  obtain ⟨K, at_marker⟩ := Classical.axiomOfChoice (bound_at u)
  refine ⟨(Finset.range (N+1)).sup K, ?_⟩
  rintro x y z t hx hy hz ht xy yz zt ⟨h,p,hh,hp,eq⟩
  have mem : h ∈ Finset.range (N+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le (bound h hh))
  exact (at_marker h t ⟨x,y,z,p,hx,hy,hz,ht,hp,xy,yz,zt,eq⟩).trans (Finset.le_sup mem)

end Erdos338.Four.Lens
