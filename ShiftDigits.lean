import ShiftData
import PairPowers

/-!
Digit arithmetic for the shifted rows. After cancelling the common factor 17,
positions 2 and 3 modulo four hold the leading and private powers. Positions
1 modulo four identify the translated summand. A sum of two codes and at most
sixteen copies of a translation power uses at most twenty powers of 32.
-/
set_option autoImplicit false
namespace Erdos338.Four.Pair.Shift

private def high (i : ℕ) := 4*((i+2)^2+i+2)+2
private def low (i k : ℕ) := 4*((i+2)^2+k)+3

private theorem slot_lt {i k : ℕ} (hk : k ≤ i+1) : low i k < high i := by
  unfold low high
  omega

private theorem sep {i j : ℕ} (h : i < j) : (i+2)^2+i+2 < (j+2)^2 := by
  have sq : (i+2+1)^2 ≤ (j+2)^2 := by
    rw [Nat.pow_two, Nat.pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at sq
  rw [Nat.pow_two]
  omega

private theorem low_eq {i k j l : ℕ} (hk : k ≤ i+1) (hl : l ≤ j+1)
    (e : low i k = low j l) : i=j ∧ k=l := by
  unfold low at e
  rcases Nat.lt_trichotomy i j with h|h|h
  · have := sep h
    omega
  · subst j
    omega
  · have := sep h
    omega

private theorem step {i j : ℕ} (h : i < j) : 32 * 32^i ≤ 32^j := by
  have p : 32^(i+1) ≤ 32^j := Nat.pow_le_pow_right (by decide) h
  rw [Nat.pow_succ, Nat.mul_comm] at p
  exact p

theorem pp_even (i k : ℕ) : pp i k % 2 = 0 := by
  unfold pp
  rw [Nat.pow_succ, Nat.pow_succ 32 (4*((i+2)^2+k)+2)]
  omega

theorem pp_large (i k : ℕ) : i + 100 < pp i k := by
  change i + 100 < 17*(32^high i + 32^low i k)
  have pk : 0 < 32^low i k := Nat.pow_pos (by decide)
  have h : high i < 32^high i := Nat.lt_pow_self (by decide)
  have : i + 8 < high i := by unfold high; omega
  omega

theorem pp_strict (i : ℕ) : StrictMono (pp i) := by
  intro k l h
  change 17*(32^high i + 32^low i k) < 17*(32^high i + 32^low i l)
  have : 32^low i k < 32^low i l :=
    Nat.pow_lt_pow_right (by decide) (by unfold low; omega)
  omega

theorem pp_cross {i j k : ℕ} (ij : i < j) (hk : k ≤ i+1) (l : ℕ) : pp i k < pp j l := by
  change 17*(32^high i + 32^low i k) < 17*(32^high j + 32^low j l)
  have pl : 0 < 32^low j l := Nat.pow_pos (by decide)
  have s := step (show high i < high j by
    have := sep ij
    unfold high
    omega)
  have sm : 32^low i k < 32^high i := Nat.pow_lt_pow_right (by decide) (slot_lt hk)
  omega

theorem pp_close {i k : ℕ} (hk : k ≤ i+1) (l r : ℕ) :
    pp i k ≤ pp i l + pp i r := by
  change 17*(32^high i + 32^low i k) ≤
    17*(32^high i + 32^low i l) + 17*(32^high i + 32^low i r)
  have pl : 0 < 32^low i l := Nat.pow_pos (by decide)
  have pr : 0 < 32^low i r := Nat.pow_pos (by decide)
  have sm : 32^low i k < 32^high i := Nat.pow_lt_pow_right (by decide) (slot_lt hk)
  omega

theorem shift_small {i t : ℕ} (ht : t ≤ 2*i+2) (k : ℕ) : 16*offs t+51 < pp i k := by
  change 16*(17*32^(4*t+1)+1)+51 < 17*(32^high i + 32^low i k)
  have pk : 0 < 32^low i k := Nat.pow_pos (by decide)
  have sq : 2*(i+2) ≤ (i+2)^2 := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  have s := step (show 4*t+1 < high i by unfold high; omega)
  have : 0 < 32^(4*t+1) := Nat.pow_pos (by decide)
  omega

private theorem index_eq {i k j l : ℕ} (hk : k ≤ i+1) (hl : l ≤ j+1)
    (e : pp i k = pp j l) : i=j ∧ k=l := by
  rcases Nat.lt_trichotomy i j with h|h|h
  · exact False.elim ((pp_cross h hk l).ne e)
  · subst j
    exact ⟨rfl,(pp_strict i).injective e⟩
  · exact False.elim ((pp_cross h hl k).ne e.symm)

/-- At place M, c is the designated coefficient. The lower terms are
bounded by one thirty-second of M per contributing power. -/
private def Chunk (M x c width : ℕ) : Prop :=
  ∃ r q : ℕ, 32*r ≤ width*M ∧ x = r + M*(c+32*q)

private theorem Chunk.add {M x y c d i j : ℕ}
    (a : Chunk M x c i) (b : Chunk M y d j) :
    Chunk M (x+y) (c+d) (i+j) := by
  obtain ⟨r,q,hx,ex⟩ := a
  obtain ⟨s,t,hy,ey⟩ := b
  refine ⟨r+s,q+t,?_,?_⟩
  · rw [Nat.add_mul]
    omega
  · have middle : c+d+32*(q+t) = (c+32*q)+(d+32*t) := by omega
    rw [middle,Nat.mul_add M (c+32*q)]
    omega

private theorem Chunk.read {M x c i : ℕ} (a : Chunk M x c i)
    (pm : 0 < M) (hi : i ≤ 31) (hc : c ≤ 31) : x / M % 32 = c := by
  obtain ⟨r,q,hr,rfl⟩ := a
  have h := Nat.mul_le_mul_right M hi
  have small : r < M := by omega
  rw [Nat.add_mul_div_left _ _ pm, Nat.div_eq_of_lt small, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

private theorem onePower (i j : ℕ) :
    Chunk (32^j) (32^i) (if i=j then 1 else 0) 1 := by
  rcases Nat.lt_trichotomy i j with h | h | h
  · refine ⟨32^i,0,?_,?_⟩
    · have step : 32^(i+1) ≤ 32^j := Nat.pow_le_pow_right (by decide) h
      rw [Nat.pow_succ] at step
      omega
    · simp [Nat.ne_of_lt h]
  · subst i
    exact ⟨0,0,by omega,by simp⟩
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ i by omega)
    refine ⟨0,32^k,by omega,?_⟩
    rw [ite_eq_right (by omega),hk,Nat.pow_add,Nat.pow_succ]
    simp only [Nat.zero_add,Nat.mul_assoc]

private theorem Chunk.scale {M x c w : ℕ} (a : Chunk M x c w) (z : ℕ) :
    Chunk M (z*x) (z*c) (z*w) := by
  obtain ⟨r,q,hx,ex⟩ := a
  refine ⟨z*r,z*q,?_,?_⟩
  · rw [Nat.mul_left_comm 32 z, Nat.mul_assoc z w]
    exact Nat.mul_le_mul_left z hx
  · rw [ex, Nat.mul_add z r, Nat.mul_left_comm z M, Nat.mul_add z c,
      Nat.mul_left_comm z 32]

private theorem raw_pp (i k : ℕ) :
    pp i k / 17 = 32^high i + 32^low i k := by
  change 17*(32^high i + 32^low i k)/17 = _
  omega

private theorem scale_pp {p : ℕ} (hp : P p) : 17*(p/17) = p := by
  obtain ⟨i,k,_,rfl⟩ := hp
  rw [raw_pp]
  rfl

private theorem private_digit {p j l : ℕ} (hp : P p) (hl : l ≤ j+1) :
    Chunk (32^low j l) (p/17) (if p=pp j l then 1 else 0) 2 := by
  obtain ⟨i,k,hk,rfl⟩ := hp
  rw [raw_pp]
  have a := onePower (high i) (low j l)
  have b := onePower (low i k) (low j l)
  rw [ite_eq_right (by unfold high low; omega)] at a
  have iff : low i k = low j l ↔ pp i k = pp j l := by
    constructor
    · intro he
      obtain ⟨rfl,rfl⟩ := low_eq hk hl he
      rfl
    · intro he
      obtain ⟨rfl,rfl⟩ := index_eq hk hl he
      rfl
  simp only [iff] at b
  simpa only [Nat.zero_add] using a.add b

private theorem read4 {a b c d z : ℕ} (pa : P a) (pb : P b) (pc : P c) (pd : P d)
    {j l : ℕ} (hl : l ≤ j+1) (hz : z = pp j l) :
    (a/17+b/17+(c/17+d/17)) / 32^low j l % 32 =
    [a,b,c,d].count z := by
  subst z
  have together := ((private_digit pa hl).add (private_digit pb hl)).add
    ((private_digit pc hl).add (private_digit pd hl))
  have bit (x : ℕ) : (if x=pp j l then 1 else 0 : ℕ) ≤ 1 := by split <;> decide
  have ha := bit a
  have hb := bit b
  have hc := bit c
  have hd := bit d
  rw [together.read (Nat.pow_pos (by decide)) (by decide) (by omega)]
  simp only [List.count_cons, List.count_nil, beq_iff_eq]
  omega

theorem pp_b4 : B4 P := by
  intro a b c d e f g h pa pb pc pd pe pf pg ph eq z
  by_cases pz : P z
  · obtain ⟨j,l,hl,hz⟩ := pz
    have same : a/17+b/17+(c/17+d/17) = e/17+f/17+(g/17+h/17) := by
      have ha := scale_pp pa
      have hb := scale_pp pb
      have hc := scale_pp pc
      have hd := scale_pp pd
      have he := scale_pp pe
      have hf := scale_pp pf
      have hg := scale_pp pg
      have hh := scale_pp ph
      omega
    rw [← read4 pa pb pc pd hl hz, ← read4 pe pf pg ph hl hz, same]
  · have miss (x : ℕ) (px : P x) : z ≠ x := fun he => pz (he.symm ▸ px)
    rw [List.count_eq_zero.mpr (by simp [miss _ pa, miss _ pb, miss _ pc, miss _ pd]),
      List.count_eq_zero.mpr (by simp [miss _ pe, miss _ pf, miss _ pg, miss _ ph])]

private theorem empty_digit {p : ℕ} (hp : P p) (t : ℕ) :
    Chunk (32^(4*t+1)) (p/17) 0 2 := by
  obtain ⟨i,k,_,rfl⟩ := hp
  rw [raw_pp]
  have a := onePower (high i) (4*t+1)
  have b := onePower (low i k) (4*t+1)
  rw [ite_eq_right (by unfold high; omega)] at a
  rw [ite_eq_right (by unfold low; omega)] at b
  exact a.add b

private theorem read_shift {a b r : ℕ} (pa : P a) (pb : P b) (rr : r < 17)
    (u t : ℕ) :
    (a/17+b/17+r*32^(4*u+1))/32^(4*t+1)%32 = (if u=t then r else 0) := by
  have digit := (onePower (4*u+1) (4*t+1)).scale r
  have coef : r*(if 4*u+1=4*t+1 then 1 else 0) = (if u=t then r else 0) := by
    split <;> split <;> omega
  rw [coef] at digit
  have both := ((empty_digit pa t).add (empty_digit pb t)).add digit
  simp only [Nat.zero_add, Nat.mul_one] at both
  exact both.read (Nat.pow_pos (by decide)) (by omega) (by split <;> omega)

/-- The residue-one position of the offset is empty in both codes.
Reading it recovers the offset even if both endpoints are unknown. -/
theorem shifted_eq {r t u a b c d : ℕ} (hr : 0 < r) (rr : r < 17)
    (pa : P a) (pb : P b) (pc : P c) (pd : P d)
    (eq : a+b+r*offs t = c+d+r*offs u) : t = u := by
  have ha := scale_pp pa
  have hb := scale_pp pb
  have hc := scale_pp pc
  have hd := scale_pp pd
  have mul (v : ℕ) : r*offs v = 17*(r*32^(4*v+1))+r := by
    rw [offs, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm r 17]
  rw [mul, mul] at eq
  have same : a/17+b/17+r*32^(4*t+1) = c/17+d/17+r*32^(4*u+1) := by omega
  have ht := read_shift pa pb rr t t
  rw [same, read_shift pc pd rr, ite_eq_left rfl] at ht
  by_contra ne
  rw [ite_eq_right (Ne.symm ne)] at ht
  omega

end Erdos338.Four.Pair.Shift
