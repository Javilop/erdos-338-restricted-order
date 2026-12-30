import ShiftModel
import ShiftFill
import ShiftDigits

/-!
For a nonzero multiplier the core has three sorts of residues. At a
multiple of 17 the two inputs must have opposite signs. Their keys
then coincide by the digit calculation.
-/
set_option autoImplicit false
namespace Erdos338.Four.Pair.Shift
variable {g : Network} {N b n m i j t k l : ℕ} {Q : ℕ → Prop}

theorem pp_mod (i k : ℕ) : pp i k % 17 = 0 := by
  unfold pp
  omega

theorem offs_mod (b t : ℕ) : b*offs t % 17 = b%17 := by
  unfold offs
  rw [Nat.mul_add, Nat.mul_one, show b*(17*32^(4*t+1)) = 17*(b*32^(4*t+1)) by
    exact Nat.mul_left_comm _ _ _]
  omega

theorem Plus.bound (h : Plus g i t) : t ≤ 2*i+2 := by
  have := g.cap i
  rcases h with rfl|rfl <;> omega

theorem Minus.bound (h : Minus g i t) : t ≤ 2*i+2 := by
  have := g.cap i
  have := g.lt i
  rcases h with rfl|rfl|rfl <;> omega

theorem Up.mod (bb : b < 17) (u : Up g N b n) : n%17 = b := by
  obtain ⟨i,k,t,_,_,_,h⟩ := u
  have := pp_mod i k
  have := offs_mod b t
  omega

theorem Down.mod (hb : 0 < b) (bb : b < 17) (d : Down g N b n) : n%17+b=17 := by
  obtain ⟨i,k,t,_,_,_,h⟩ := d
  have := pp_mod i k
  have := offs_mod b t
  omega

theorem core_pos (bb : b < 17) (h : core g N b n) : 0 < n := by
  rcases h with f|u|d
  · exact f.1
  · obtain ⟨i,k,t,_,_,_,e⟩ := u
    have := pp_large i k
    omega
  · obtain ⟨i,k,t,_,_,a,e⟩ := d
    have := shift_small a.bound k
    have m := Nat.mul_le_mul_right (offs t) (show b ≤ 16 by omega)
    omega

theorem minimal (g : Network) (N : ℕ) (bb : b < 17) :
    Admissible g N b (core g N b) :=
  ⟨bb,fun h => (Nat.lt_irrefl 0) (core_pos bb h),fun _ h => h,rfl⟩

private theorem residue (hb : 0 < b) (bb : b < 17) (h : core g N b n) :
    Fill b n ∨ n%17=b ∨ n%17+b=17 ∨ n%17=0 := by
  rcases h with f|u|d
  · exact Or.inl f
  · exact Or.inr (Or.inl (u.mod bb))
  · exact Or.inr (Or.inr (Or.inl (d.mod hb bb)))

theorem core_away (hb : 0 < b) (bb : b < 17) (h : core g N b n) :
    n%17 ≠ 0 := by
  rcases h with f|u|d
  · exact fill_nonzero hb bb f
  · have := u.mod bb
    omega
  · have := d.mod hb bb
    omega

private theorem signed (hb : 0 < b) (bb : b < 17)
    (x : core g N b n) (y : core g N b m) (e : (n+m)%17=0) :
    (Up g N b n ∧ Down g N b m) ∨ (Up g N b m ∧ Down g N b n) := by
  have x0 : ¬Fill b n := fun f => fill_avoids hb bb f (residue hb bb y) e
  have y0 : ¬Fill b m := fun f => fill_avoids hb bb f (residue hb bb x) (by rwa [Nat.add_comm])
  rcases x.resolve_left x0 with p|p <;> rcases y.resolve_left y0 with q|q
  · have := p.mod bb
    have := q.mod bb
    omega
  · exact Or.inl ⟨p,q⟩
  · exact Or.inr ⟨q,p⟩
  · have := p.mod hb bb
    have := q.mod hb bb
    omega

theorem locate_cell {i j k l : ℕ} (a : k ≤ i+1) (c : l ≤ j+1)
    (eq : pp i k = pp j l) : i = j := by
  rcases Nat.lt_trichotomy i j with h|h|h
  · exact False.elim ((pp_cross h a l).ne eq)
  · exact h
  · exact False.elim ((pp_cross h c k).ne eq.symm)

theorem matched (p : Plus g i t) (q : Minus g j t) : Touch g i j := by
  unfold Touch
  have := g.lt i
  rcases p with p|p <;> rcases q with q|q|q <;> omega

theorem Touch.symm (p : Touch g i j) : Touch g j i := by
  unfold Touch at *
  tauto

private theorem signed_touch (hb : 0 < b) (bb : b < 17)
    (hk : k ≤ i+1) (hl : l ≤ j+1)
    (x : Up g N b n) (y : Down g N b m) (e : n+m = pp i k + pp j l) :
    Touch g i j := by
  obtain ⟨c,a,t,_,ha,u,w⟩ := x
  obtain ⟨d,f,v,_,hf,z,w'⟩ := y
  have ca : P (pp c a) := ⟨c,a,ha,rfl⟩
  have df : P (pp d f) := ⟨d,f,hf,rfl⟩
  have ik : P (pp i k) := ⟨i,k,hk,rfl⟩
  have jl : P (pp j l) := ⟨j,l,hl,rfl⟩
  have tv := shifted_eq (t:=t) (u:=v) hb bb ca df ik jl (by omega)
  subst v
  have cd := matched u z
  rcases uniquePair pp_b4 ca df ik jl (by omega) with ⟨e₁,e₂⟩|⟨e₁,e₂⟩
  · rwa [← locate_cell ha hk e₁, ← locate_cell hf hl e₂]
  · rw [← locate_cell hf hk e₂, ← locate_cell ha hl e₁]
    exact cd.symm

/-- Only the support of the pair sums is used in this implication. -/
theorem filtered (hb : 0 < b) (bb : b < 17)
    (fixed : pairs Q = pairs (core g N b)) : Filtered g N Q := by
  intro i j k l _ _ hk hl entry
  rw [fixed] at entry
  obtain ⟨n,m,x,y,_,e⟩ := entry
  have h : (n+m)%17 = 0 := by
    have := pp_mod i k
    have := pp_mod j l
    omega
  rcases signed hb bb x y h with ⟨u,d⟩|⟨u,d⟩
  · exact signed_touch hb bb hk hl u d e
  · exact signed_touch hb bb hk hl u d (by rwa [Nat.add_comm])

private theorem opposite (hb : 0 < b) (bb : b < 17)
    (ni : N ≤ i) (nj : N ≤ j) (hk : k ≤ i+1) (hl : l ≤ j+1)
    (up : Plus g i t) (dn : Minus g j t) :
    pairs (core g N b) (pp i k + pp j l) := by
  let u := pp i k + b*offs t
  let v := pp j l - b*offs t
  have big := shift_small dn.bound l
  have small := Nat.mul_le_mul_right (offs t) (show b ≤ 16 by omega)
  have plus : Up g N b u := ⟨i,k,t,ni,hk,up,rfl⟩
  have minus : Down g N b v := ⟨j,l,t,nj,hl,dn,by unfold v; omega⟩
  have := plus.mod bb
  have := minus.mod hb bb
  exact ⟨u,v,Or.inr (Or.inl plus),Or.inr (Or.inr minus),by omega,by unfold u v; omega⟩

theorem realised (hb : 0 < b) (bb : b < 17)
    (ni : N ≤ i) (nj : N ≤ j) (hk : k ≤ i+1) (hl : l ≤ j+1)
    (hit : Touch g i j) :
    pairs (core g N b) (pp i k + pp j l) := by
  rcases hit with h|h|h
  · subst j
    exact opposite hb bb ni nj hk hl (Or.inl rfl) (Or.inl rfl)
  · exact opposite hb bb ni nj hk hl (Or.inr rfl) (Or.inr (Or.inl (by rw [h])))
  · rw [Nat.add_comm]
    exact opposite hb bb nj ni hl hk (Or.inr rfl) (Or.inr (Or.inl (by rw [h])))

theorem exact_edge (hq : Admissible g N b Q) (hb : 0 < b)
    (ni : N ≤ i) (nj : N ≤ j) (hk : k ≤ i+1) (hl : l ≤ j+1) :
    pairs Q (pp i k + pp j l) ↔ Touch g i j := by
  refine ⟨filtered hb hq.small hq.fixed i j k l ni nj hk hl,?_⟩
  rw [hq.fixed]
  exact realised hb hq.small ni nj hk hl

end Erdos338.Four.Pair.Shift
