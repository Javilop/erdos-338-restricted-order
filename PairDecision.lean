import PairPositive
import PairOrders

/-!
The converse. Two disjoint links identify common anchors in both
columns. The last three positions of a long run cannot all admit
words, since two such words would agree in parity.
-/
set_option autoImplicit false
namespace Erdos338.Four.Pair
noncomputable section

variable {P Q E W : ℕ → Prop}

/-- Long runs give obstructions arbitrarily far out. This is the only
direction that needs the inverse description of a missing row. -/
theorem inverse (hp : B4 P) (hq : B4 Q) (N : ℕ)
    (run : Run (shadow P Q E W) (N+4)) :
    ∃ n, N ≤ n ∧ n ∉ resSumset (basis P Q E W) 3 := by
  obtain ⟨w,d,u,hw,hd,cols,grow,links⟩ := run
  obtain ⟨p,hp0,px⟩ := align hp (D:=shadow P Q E W) (fun _ a => a.1)
    (by omega) hw hd cols grow links
  obtain ⟨q,hq0,qx⟩ := align hq (D:=shadow P Q E W) (fun _ a => a.2.1)
    (by omega) hw hd cols grow links
  have pq : p = q := by omega
  subst q
  let z := fun i => u i - p
  have high (i : ℕ) (hi : i < N+4) : i ≤ z i := by
    induction i with
    | zero => omega
    | succ i ih =>
      have ip := (px i (by omega)).1
      have := ih (by omega)
      have := grow i (i+1) (by omega) hi
      dsimp [z] at *
      omega
  by_contra miss
  have get (i : ℕ) (hi : N < i) (ik : i < N+4) : ∃ t, Word E W (z i) t := by
    by_contra fail
    have := high i ik
    have b : Fail P Q E W (z i) := ⟨(px i ik).2,(qx i ik).2,fail⟩
    exact miss ⟨line (z i), by unfold line; omega, obstruction (by omega) b⟩
  have different {i j t r : ℕ} (a : Word E W (z i) t) (b : Word E W (z j) r)
      (ij : i < j) (jk : j < N+4) (near : j ≤ i+2) : t%2 ≠ r%2 := by
    intro same
    obtain ⟨s,hs,e⟩ := links i j ij jk near
    obtain ⟨le1,v1⟩ := px i (by omega)
    obtain ⟨le2,v2⟩ := px j jk
    have := grow i j ij jk
    exact hs.2.2 ⟨z i,z j,t,r,v1,v2,by dsimp [z]; omega,by dsimp [z]; omega,a,b,same⟩
  obtain ⟨t,a⟩ := get (N+1) (by omega) (by omega)
  obtain ⟨r,b⟩ := get (N+2) (by omega) (by omega)
  obtain ⟨s,c⟩ := get (N+3) (by omega) (by omega)
  have := different a b (by omega) (by omega) (by omega)
  have := different a c (by omega) (by omega) (by omega)
  have := different b c (by omega) (by omega) (by omega)
  omega

/-- A criterion on four sets read from individual progressions of A. -/
def criterion (P Q E W : ℕ → Prop) : Prop :=
  ∃ k, 0 < k ∧ ¬ Run (shadow P Q E W) k

theorem decision (hp : B4 P) (hq : B4 Q) :
    restrictedOrder (basis P Q E W) = basisOrder (basis P Q E W) ↔
      criterion P Q E W := by
  have ho := ordinary P Q E W
  constructor
  · intro eq
    have hr := attained_restricted (eq.le.trans (basisOrder_le ho))
    obtain ⟨N,tail⟩ := Filter.eventually_atTop.mp hr
    refine ⟨N+4,by omega,?_⟩
    intro run
    obtain ⟨n,hn,bad⟩ := inverse hp hq N run
    exact bad (tail n hn)
  · rintro ⟨k,hk,stop⟩
    exact (Four.eq_order _ ⟨3,ho⟩).mpr
      ⟨3,ho,leastThree P Q E W,_,fun _ inc _ => force hp hk stop inc⟩

end
end Erdos338.Four.Pair
