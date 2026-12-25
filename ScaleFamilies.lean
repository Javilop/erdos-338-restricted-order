import ScaleInput
import Mathlib.NumberTheory.SumFourSquares

/-! An infinite family of bases obtained by translating only the odd squares. -/
set_option autoImplicit false
namespace Erdos338.Overlap.Scales
open Finset

variable {A : Set ℕ} {h b n : ℕ}

/-- The residue 3c+4 modulo 8 cannot be attained in three slots. -/
theorem least_four (ok : Aligned A) (ho : HasOrder A h) : 4 ≤ h := by
  by_contra! hlt
  obtain ⟨c,p,layer⟩ := ok 0
  obtain ⟨N,far⟩ := Filter.eventually_atTop.mp ho
  obtain ⟨S,sub,sz,eq⟩ := far (8*N + 3*c + 4) (by omega)
  let D := S.filter (fun x => x%4 = 0)
  let U := S.filter (fun x => ¬x%4 = 0)
  have both : D + U = S := Multiset.filter_add_not _ _
  have small : D.card + U.card ≤ 3 := by rw [← Multiset.card_add,both]; omega
  have total : D.sum + U.sum = 8*N + 3*c + 4 := by rw [← Multiset.sum_add,both,eq]
  have zd := uniform_sum (S:=D) (m:=4) (c:=0) (fun _ x => (Multiset.mem_filter.mp x).2)
  have zu := uniform_sum (S:=U) (m:=8) (c:=c) (by
    intro x g
    obtain ⟨y,z⟩ := Multiset.mem_filter.mp g
    exact (layer x (by simpa using sub x y)).resolve_left z)
  unfold Nat.ModEq at zd zu
  rw [Nat.mul_zero] at zd
  rcases (show U.card = 0 ∨ U.card = 1 ∨ U.card = 2 ∨ U.card = 3 by omega) with u|u|u|u
  · rw [u] at zu; omega
  · rw [u] at zu; omega
  · rw [u] at zu; omega
  have e : D = 0 := Multiset.card_eq_zero.mp (by omega)
  rw [e,Multiset.sum_zero] at total
  rw [u] at zu
  omega

/-- This adds 2b to every odd square and fixes every even square. -/
def raised (b n : ℕ) := n^2 + 2*b*(n^2%4)

def shifted (b : ℕ) : Set ℕ := {a | ∃ n : ℕ, 0 < n ∧ a = raised b n}

theorem square_low (n : ℕ) : n^2%4 = 0 ∨ n^2%4 = 1 := by
  have := square_residue n
  omega

theorem shifted_aligned (b : ℕ) : Aligned (shifted b) := by
  intro r
  cases r with
  | zero =>
    refine ⟨(1+2*b)%8,by omega,?_⟩
    rintro a ⟨n,_,e⟩
    simp only [Nat.pow_zero,Nat.one_mul,raised] at e
    rcases square_residue n with s|s
    · left
      rw [e,s,Nat.mul_zero,Nat.add_zero,s]
    right
    rw [e,show n^2%4 = 1 by omega,Nat.mul_one]
    omega
  | succ r =>
    refine ⟨1,rfl,?_⟩
    rintro a ⟨n,_,e⟩
    unfold raised at e
    rcases square_low n with s|s
    · rw [s,Nat.mul_zero,Nat.add_zero] at e
      obtain ⟨u,rfl⟩ := square_division e
      exact square_residue u
    rw [s,Nat.mul_one,Nat.pow_succ',Nat.mul_assoc] at e
    omega

/-- Choose how many odd roots are required in the auxiliary four-square sum. -/
theorem odd_slots (large : 6*b ≤ n) (nz : n%4 ≠ 0) :
    ∃ s : ℕ, 1 ≤ s ∧ s ≤ 3 ∧ 2*b*s ≤ n ∧ (n - 2*b*s)%4 = s := by
  rcases (show n%4 = 1 ∨ n%4 = 2 ∨ n%4 = 3 by omega) with a|a|a
  · by_cases h : b%2 = 0
    · exact ⟨1,by omega⟩
    exact ⟨3,by omega⟩
  · exact ⟨2,by omega⟩
  by_cases h : b%2 = 0
  · exact ⟨3,by omega⟩
  exact ⟨1,by omega⟩

theorem even_shift (b n : ℕ) : raised b (2*n) = 4*n^2 := by
  rw [raised,Nat.mul_pow,show (2:ℕ)^2 = 4 by decide,
    show (4*n^2)%4 = 0 by omega,Nat.mul_zero,Nat.add_zero]

theorem four_raised (large : 6*b ≤ n) :
    ∃ i j p q, raised b i + raised b j + raised b p + raised b q = n := by
  by_cases z : n%4 = 0
  · obtain ⟨i,j,p,q,eq⟩ := Nat.sum_four_squares (n/4)
    refine ⟨2*i,2*j,2*p,2*q,?_⟩
    rw [even_shift,even_shift,even_shift,even_shift]
    omega
  obtain ⟨s,u,v,f,r⟩ := odd_slots large z
  obtain ⟨i,j,p,q,eq⟩ := Nat.sum_four_squares (n-2*b*s)
  have count : i^2%4 + j^2%4 + p^2%4 + q^2%4 = s := by
    have := square_low i
    have := square_low j
    have := square_low p
    have := square_low q
    omega
  have change := congrArg (2*b * ·) count
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_add] at change
  refine ⟨i,j,p,q,?_⟩
  unfold raised
  omega

theorem shifted_order (lo : shifted b ⊆ A) : HasOrder A 4 := by
  refine Filter.eventually_atTop.mpr ⟨6*b,?_⟩
  intro n large
  obtain ⟨i,j,p,q,eq⟩ := four_raised large
  let S := raised b i ::ₘ raised b j ::ₘ raised b p ::ₘ raised b q ::ₘ (0 : Multiset ℕ)
  let T := S.filter (fun a => 0 < a)
  have pos (s : ℕ) (u : 0 < raised b s) : raised b s ∈ A := by
    have : 0 < s := by
      by_contra! h
      simp [show s = 0 by omega,raised] at u
    exact lo ⟨s,this,rfl⟩
  have clean (U : Multiset ℕ) : (U.filter (fun a => 0 < a)).sum = U.sum := by
    induction U using Multiset.induction_on with
    | empty => simp
    | cons a U ih =>
      by_cases p : 0 < a
      · simp [p,ih]
      simp [show a=0 by omega,ih]
  refine ⟨T,?_,(Multiset.card_le_card (Multiset.filter_le _ _)).trans (by simp [S]),?_⟩
  · intro a h
    obtain ⟨e,d⟩ := Multiset.mem_filter.mp h
    simp only [S,Multiset.mem_cons,Multiset.notMem_zero,or_false] at e
    rcases e with rfl|rfl|rfl|rfl <;> exact pos _ d
  exact (clean S).trans (by simpa [S,Nat.add_assoc] using eq)

/-- The set may contain arbitrary additional labels respecting alignment.
The case b=0 includes the ordinary positive squares. -/
theorem shifted_interval (lo : shifted b ⊆ A) (ok : Aligned A) :
    HasOrder A 4 ∧ (∀ t, HasOrder A t → 4 ≤ t) ∧ ∀ k : ℕ, 0 < k → ¬ reaches A 4 k :=
  ⟨shifted_order lo,fun _ => least_four ok,fun _ => basis_obstruction ok (shifted_order lo)⟩

theorem shifted_basis (b : ℕ) :
    HasOrder (shifted b) 4 ∧ (∀ t, HasOrder (shifted b) t → 4 ≤ t) ∧
      ∀ k : ℕ, 0 < k → ¬ reaches (shifted b) 4 k :=
  shifted_interval (Set.Subset.refl _) (shifted_aligned b)

end Erdos338.Overlap.Scales
