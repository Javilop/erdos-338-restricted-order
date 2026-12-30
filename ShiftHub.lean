import ShiftWidth
import ShiftCore

/-!
Every cell has the lower translate with key zero.  Cells selected by Z
also supply the centre and the upper translate for that key.  Consequently
a selected cell gives an edge to every other cell, while old edges
between the unselected cells are the only ones there.
-/
set_option autoImplicit false
namespace Erdos338.Four.Pair.Shift

variable {g : Network} {N b n m i j k l : ℕ} {Z Q : ℕ → Prop}

theorem hub_minimal (g : Network) (N : ℕ) {b : ℕ} (Z : ℕ → Prop)
    (hb : 0 < b) (bb : b < 17) : Layout g N b Z (hub g N b Z) := by
  refine ⟨hb,bb,?_,fun _ h => h,rfl⟩
  rintro (hc | ⟨i,k,_,_,_,eq⟩)
  · exact Nat.lt_irrefl 0 (core_pos bb hc)
  · have := pp_large i k
    rcases eq with eq|eq <;> omega

theorem hub_empty (g : Network) (N b : ℕ) :
    hub g N b (fun _ => False) = core g N b := by
  funext n
  simp [hub]

theorem asLayout (hq : Admissible g N b Q) (hb : 0 < b) :
    Layout g N b (fun _ => False) Q := by
  refine ⟨hb,hq.small,hq.pos,?_,?_⟩
  · rw [hub_empty]
    exact hq.contains
  · rw [hub_empty]
    exact hq.fixed

private theorem recover_mark {c d a f : ℕ}
    (hk : k ≤ i+1) (hl : l ≤ j+1) (ha : a ≤ c+1) (hf : f ≤ d+1) (zc : Z c)
    (eq : pp c a + pp d f = pp i k + pp j l) : Z i ∨ Z j := by
  have ca : P (pp c a) := ⟨c,a,ha,rfl⟩
  have df : P (pp d f) := ⟨d,f,hf,rfl⟩
  have ik : P (pp i k) := ⟨i,k,hk,rfl⟩
  have jl : P (pp j l) := ⟨j,l,hl,rfl⟩
  rcases uniquePair pp_b4 ca df ik jl eq with ⟨e,_⟩|⟨e,_⟩
  · exact Or.inl (locate_cell ha hk e ▸ zc)
  · exact Or.inr (locate_cell ha hl e ▸ zc)

/-- As soon as one of the two entries is an addition to the core,
at least one of the two cells in the target sum is selected. -/
private theorem extra_hit {c a : ℕ} (hb : 0 < b) (bb : b < 17)
    (hk : k ≤ i+1) (hl : l ≤ j+1) (ha : a ≤ c+1) (zc : Z c)
    (choice : n = pp c a ∨ n = pp c a + b*offs 0)
    (other : hub g N b Z m) (eq : n + m = pp i k + pp j l) : Z i ∨ Z j := by
  have ca0 := pp_mod c a
  have delta := offs_mod b 0
  have zero : (n+m)%17 = 0 := by
    have := pp_mod i k
    have := pp_mod j l
    omega
  rcases other with hc|⟨d,f,_,hf,_,other⟩
  · have nonzero := core_away hb bb hc
    rcases choice with centre|up
    · omega
    have nu : n%17 = b := by omega
    rcases hc with fill|raised|lowered
    · exact (fill_avoids hb bb fill (Or.inr (Or.inl nu)) (by rwa [Nat.add_comm])).elim
    · have := raised.mod bb
      omega
    · obtain ⟨d,f,t,_,hf,_,down⟩ := lowered
      have ca : P (pp c a) := ⟨c,a,ha,rfl⟩
      have df : P (pp d f) := ⟨d,f,hf,rfl⟩
      have ik : P (pp i k) := ⟨i,k,hk,rfl⟩
      have jl : P (pp j l) := ⟨j,l,hl,rfl⟩
      have key := shifted_eq (t:=0) (u:=t) hb bb ca df ik jl (by omega)
      subst t
      exact recover_mark hk hl ha hf zc (by omega)
  · have df0 := pp_mod d f
    apply recover_mark hk hl ha hf zc
    rcases choice with h|h <;> rcases other with h'|h' <;> omega

/-- A selected first cell supplies the upper translate at key zero.
The lower translate in the second cell is already in the core. -/
private theorem hub_key (g : Network) (hb : 0 < b) (bb : b < 17)
    (ni : N ≤ i) (nj : N ≤ j) (hk : k ≤ i+1) (hl : l ≤ j+1) (zi : Z i) :
    pairs (hub g N b Z) (pp i k + pp j l) := by
  let u := pp i k + b*offs 0
  let v := pp j l - b*offs 0
  have big := shift_small (i:=j) (t:=0) (by omega) l
  have small := Nat.mul_le_mul_right (offs 0) (show b ≤ 16 by omega)
  have plus : hub g N b Z u := Or.inr ⟨i,k,ni,hk,zi,Or.inr rfl⟩
  have minus : Down g N b v :=
    ⟨j,l,0,nj,hl,Or.inr (Or.inr rfl),by unfold v; omega⟩
  have vp := minus.mod hb bb
  have up : u%17 = b := by
    have := pp_mod i k
    have := offs_mod b 0
    unfold u
    omega
  exact ⟨u,v,plus,Or.inl (Or.inr (Or.inr minus)),by omega,by unfold u v; omega⟩

/-- This also holds for a repeated target point. The two entries
realizing its double are distinct because their residues are opposite. -/
theorem hub_edge (hq : Layout g N b Z Q)
    (ni : N ≤ i) (nj : N ≤ j) (hk : k ≤ i+1) (hl : l ≤ j+1) :
    pairs Q (pp i k + pp j l) ↔ Z i ∨ Z j ∨ Touch g i j := by
  have hb := hq.positive
  have bb := hq.small
  rw [hq.fixed]
  constructor
  · rintro ⟨n,m,x,y,ne,eq⟩
    rcases x with cx | ⟨c,a,_,ha,zc,choice⟩
    · rcases y with cy | ⟨c,a,_,ha,zc,choice⟩
      · have pair : pairs (core g N b) (pp i k + pp j l) := ⟨n,m,cx,cy,ne,eq⟩
        exact Or.inr (Or.inr (filtered hb bb (minimal g N bb).fixed i j k l ni nj hk hl pair))
      · have mark := extra_hit hb bb hk hl ha zc choice
          (show hub g N b Z n from Or.inl cx) (by rwa [Nat.add_comm])
        exact mark.imp_right Or.inl
    · have mark := extra_hit hb bb hk hl ha zc choice y eq
      exact mark.imp_right Or.inl
  · rintro (zi|zj|hit)
    · exact hub_key g hb bb ni nj hk hl zi
    · rw [Nat.add_comm]
      exact hub_key g hb bb nj ni hl hk zj
    · obtain ⟨x,y,hx,hy,ne,eq⟩ := realised hb bb ni nj hk hl hit
      exact ⟨x,y,Or.inl hx,Or.inl hy,ne,eq⟩

end Erdos338.Four.Pair.Shift
