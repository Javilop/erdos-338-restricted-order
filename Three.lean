import Four
import Mathlib.Data.Finset.Sort

/-!
Sharpness of the four-vertex test. For a basis of order two, remove (s,2s]
for each s = 8,64,512,... from the positive integers. The graph of any six
challenge values contains a triangle although the two orders differ.
-/
set_option autoImplicit false
namespace Erdos338.Four
open Finset
open scoped Classical
noncomputable section

/-- K3 in precisely the same graph as the K4 test. -/
def triangle (A : Set ℕ) (h : ℕ) (x : ℕ → ℕ) (m : ℕ) : Prop :=
  ∃ a b c : ℕ, a < b ∧ b < c ∧
    a ∈ resSumset A h ∧ b ∈ resSumset A h ∧ c ∈ resSumset A h ∧
    edge x m a b ∧ edge x m a c ∧ edge x m b c

def threeTest (A : Set ℕ) (h : ℕ) : Prop :=
  ∃ m : ℕ, ∀ x : ℕ → ℕ, StrictMono x →
    (∀ i < m, collision A h (x i)) → triangle A h x m

namespace Sharp
def scale (i : ℕ) := 8^(i+1)
def B : Set ℕ := {n | 0 < n ∧ ∀ i, n ≤ scale i ∨ 2*scale i < n}

theorem size (i : ℕ) : 8 ≤ scale i := by
  exact Nat.pow_le_pow_right (i:=1) (n:=8) (by decide) (by omega)

theorem jump {i j : ℕ} (p : i < j) : 8 * scale i ≤ scale j := by
  dsimp [scale]
  rw [Nat.mul_comm,← pow_succ]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem kept {n i : ℕ} (lo : scale i < 4*n) (hi : n ≤ scale i) : n ∈ B := by
  have := size i
  refine ⟨by omega,?_⟩
  intro j
  rcases lt_trichotomy j i with l|l|l
  · have := jump l
    right
    omega
  · exact Or.inl (l.symm ▸ hi)
  · have := jump l
    left
    omega

theorem absent (i : ℕ) : 2*scale i ∉ B := by
  intro h
  have := h.2 i
  have := size i
  omega

/-- All positive integers except the specified endpoints are simple sums. -/
theorem good {n : ℕ} (p : 0 < n) (avoid : ∀ i, n ≠ 2*scale i) :
    n ∈ resSumset B 2 := by
  by_cases hn : n ∈ B
  · exact ⟨{n},by simpa using hn,by simp,by simp⟩
  obtain ⟨i,u,v⟩ : ∃ i, scale i < n ∧ n ≤ 2*scale i := by
    change ¬(0 < n ∧ ∀ i, n ≤ scale i ∨ 2*scale i < n) at hn
    simp only [p,true_and] at hn
    push Not at hn
    exact hn
  have := avoid i
  have := size i
  let a := (n-1)/2
  let b := n-a
  have ha : a ∈ B := kept (i:=i) (by dsimp [a]; omega) (by dsimp [a]; omega)
  have hb : b ∈ B := kept (i:=i) (by dsimp [b,a]; omega) (by dsimp [b,a]; omega)
  have ne : a ≠ b := by dsimp [b,a]; omega
  refine ⟨{a,b},?_,by simp [ne],?_⟩
  · intro j h
    simp at h
    rcases h with rfl|rfl <;> assumption
  · rw [sum_pair ne]
    dsimp [b,a]
    omega

theorem bad (i : ℕ) : 2*scale i ∉ resSumset B 2 := by
  rintro ⟨S,sub,sz,eq⟩
  have pos := size i
  have low (a : ℕ) (p : a ∈ S) : a ≤ scale i := by
    have := (sub a p).2 i
    have b : a ≤ ∑ j ∈ S, j := (Overlap.symbol_le_total (u:=S.val) p).trans_eq (sum_val S)
    omega
  rcases (show S.card = 0 ∨ S.card = 1 ∨ S.card = 2 by omega) with z|z|z
  · rw [card_eq_zero.mp z,sum_empty] at eq
    omega
  · obtain ⟨a,rfl⟩ := card_eq_one.mp z
    have := low a (by simp)
    rw [sum_singleton] at eq
    omega
  · obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp z
    have := low a (by simp)
    have := low b (by simp)
    rw [sum_pair ab] at eq
    omega

theorem ordinary : HasOrder B 2 := by
  refine Filter.eventually_atTop.mpr ⟨1,?_⟩
  intro n pos
  by_cases h : ∃ i, n = 2*scale i
  · obtain ⟨i,rfl⟩ := h
    have := size i
    have q : scale i ∈ B := kept (i:=i) (by omega) le_rfl
    exact ⟨{scale i,scale i},by simpa using q,by simp,by simp [two_mul]⟩
  obtain ⟨S,sub,sz,eq⟩ := good pos (not_exists.mp h)
  exact ⟨S.val,fun _ p => sub _ p,sz,(sum_val S).trans eq⟩

theorem minimum (t : ℕ) (ho : HasOrder B t) : 2 ≤ t := by
  obtain ⟨N,g⟩ := Filter.eventually_atTop.mp ho
  have hi : N+1 < scale N := Nat.lt_pow_self (by decide)
  obtain ⟨S,p,q,e⟩ := g (2*scale N) (by omega)
  by_contra fail
  rcases (show S.card = 0 ∨ S.card = 1 by omega) with z|z
  · rw [Multiset.card_eq_zero.mp z,Multiset.sum_zero] at e
    omega
  obtain ⟨a,rfl⟩ := Multiset.card_eq_one.mp z
  rw [Multiset.sum_singleton] at e
  exact absent N (e ▸ p a (by simp))

theorem different : restrictedOrder B ≠ basisOrder B := by
  intro e
  have h := attained_restricted (e.le.trans (basisOrder_le ordinary))
  obtain ⟨N,g⟩ := Filter.eventually_atTop.mp h
  have hi : N+1 < scale N := Nat.lt_pow_self (by decide)
  exact bad N (g _ (by omega))

theorem middle {i y : ℕ} (lo : scale i < 2*y) (hi : y < 2*scale i) :
    y ∈ resSumset B 2 := by
  apply good (by omega)
  intro j
  rcases lt_trichotomy j i with l|l|l
  · have := jump l
    omega
  · subst j
    omega
  · have := jump l
    omega

private theorem avoid_endpoint {n : ℕ} (p : 0 < n) (no : n ∉ resSumset B 2) :
    ∃ i, n = 2*scale i := by
  by_contra fail
  exact no (good p (not_exists.mp fail))

private theorem bound {i j : ℕ} (hi : scale i < scale j) :
    8 * scale i ≤ scale j := by
  rcases lt_trichotomy i j with l|l|l
  · exact jump l
  · exact (hi.ne (by rw [l])).elim
  · have := jump l
    omega

/-- Four bad values give a triangle via three edges incident to the largest
input. The three output values all lie in a window with no bad endpoints. -/
theorem four_bad {x : ℕ → ℕ} {m i j l w : ℕ} (ij : i < j) (jl : j < l) (lw : l < w)
    (wm : w < m) (inc : StrictMono x)
    (e : ∃ a, x i = 2*scale a) (f : ∃ b, x j = 2*scale b)
    (g : ∃ c, x l = 2*scale c) (h : ∃ d, x w = 2*scale d) :
    triangle B 2 x m := by
  obtain ⟨a,pa⟩ := e
  obtain ⟨b,pb⟩ := f
  obtain ⟨c,pc⟩ := g
  obtain ⟨d,pd⟩ := h
  have as := inc ij
  have bs := inc jl
  have cs := inc lw
  have ds := bound (show scale c < scale d by omega)
  let u := scale d + scale a + scale b - scale c
  let v := scale d + scale a + scale c - scale b
  let z := scale d + scale b + scale c - scale a
  refine ⟨u,v,z,?_,?_,middle (i:=d) ?_ ?_,middle (i:=d) ?_ ?_,middle (i:=d) ?_ ?_,
    ⟨i,w,by omega,wm,?_⟩,⟨j,w,by omega,wm,?_⟩,⟨l,w,lw,wm,?_⟩⟩
  all_goals dsimp [u,v,z]; omega

/-- In fact the triangle property holds for the first six terms of every
strictly increasing positive sequence, without any restriction on its rows. -/
theorem six (x : ℕ → ℕ) (inc : StrictMono x) (pos : ∀ i < 6, 0 < x i) :
    triangle B 2 x 6 := by
  let P := fun i => x i ∈ resSumset B 2
  have count := card_filter_add_card_filter_not (s:=range 6) P
  rw [card_range] at count
  by_cases enough : 3 ≤ ((range 6).filter P).card
  · obtain ⟨t,sub,sz⟩ := exists_subset_card_eq enough
    let f := t.orderEmbOfFin sz
    have mem (i : Fin 3) : f i < 6 ∧ x (f i) ∈ resSumset B 2 := by
      obtain ⟨p,q⟩ := mem_filter.mp (sub (t.orderEmbOfFin_mem sz i))
      exact ⟨mem_range.mp p,q⟩
    have a : f 0 < f 1 := f.strictMono (by decide)
    have b : f 1 < f 2 := f.strictMono (by decide)
    exact ⟨x (f 0),x (f 1),x (f 2),inc a,inc b,(mem 0).2,(mem 1).2,(mem 2).2,
      ⟨_,_,a,(mem 1).1,rfl⟩,⟨_,_,a.trans b,(mem 2).1,rfl⟩,⟨_,_,b,(mem 2).1,rfl⟩⟩
  have many : 4 ≤ ((range 6).filter fun i => ¬ P i).card := by omega
  obtain ⟨t,sub,sz⟩ := exists_subset_card_eq many
  let f := t.orderEmbOfFin sz
  have mem (i : Fin 4) : f i < 6 ∧ ∃ a, x (f i) = 2*scale a := by
    obtain ⟨p,q⟩ := mem_filter.mp (sub (t.orderEmbOfFin_mem sz i))
    have r := mem_range.mp p
    exact ⟨r,avoid_endpoint (pos _ r) q⟩
  exact four_bad (i:=f 0) (j:=f 1) (l:=f 2) (w:=f 3)
    (f.strictMono (by decide)) (f.strictMono (by decide)) (f.strictMono (by decide))
    (mem 3).1 inc (mem 0).2 (mem 1).2 (mem 2).2 (mem 3).2

theorem passes : threeTest B 2 := by
  refine ⟨6,?_⟩
  intro x inc rep
  apply six _ inc
  intro i hi
  obtain ⟨R,sub,_,badR,e⟩ := rep i hi
  have ne : R ≠ 0 := by
    intro z
    apply badR
    simp [z]
  obtain ⟨a,ha⟩ := Multiset.card_pos_iff_exists_mem.mp (Multiset.card_pos.mpr ne)
  exact (sub a ha).2.trans_le ((Overlap.symbol_le_total ha).trans_eq e)

theorem sharp : ∃ A : Set ℕ, HasOrder A 2 ∧ (∀ t, HasOrder A t → 2 ≤ t) ∧
    threeTest A 2 ∧ ¬ test A 2 ∧ restrictedOrder A ≠ basisOrder A := by
  refine ⟨B,ordinary,minimum,passes,?_,different⟩
  exact fun h => different ((eq_order B ⟨2,ordinary⟩).mpr ⟨2,ordinary,minimum,h⟩)

end Sharp
end
end Erdos338.Four
