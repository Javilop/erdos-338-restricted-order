import LensDigits
import LensFillData

/-! Every index has a private digit. There is a dense initial packet in
the order of the indices, followed by an unbounded sequence. -/
set_option autoImplicit false
namespace Erdos338.Four.Lens.Window
open Mask
variable {N p q : ℕ} {S : ℕ → Prop}

def P (N x : ℕ) : Prop := ∃ i, x = point N i
def packet (N x : ℕ) : Prop := P N x ∧ x ≤ point N N
def Q (N : ℕ) (S : ℕ → Prop) := col (packet N) S
def A (N : ℕ) (S : ℕ → Prop) := basis (P N) (Q N S) (fun _ => False)

theorem sparse (N : ℕ) : uniqueSix (P N) :=
  digit_six (N:=N) (fun _ h => h)

theorem even (N : ℕ) : allEven (P N) := by
  rintro _ ⟨i,rfl⟩
  exact point_even _ _

private def L (N : ℕ) := 32^(2*(N+1))

private theorem lower (pP : P N p) : L N < p := by
  obtain ⟨i,rfl⟩ := pP
  exact Nat.lt_add_of_pos_right (Nat.pow_pos (by decide))

private theorem sixty (N : ℕ) : 64 ≤ L N := by
  have h : 32^2 ≤ L N := Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem neatP (N : ℕ) : neat (P N) := by
  intro p h
  refine ⟨(sixty N).trans (lower h).le,?_⟩
  obtain ⟨i,rfl⟩ := h
  unfold point
  rw [show 2*(N+1) = 2*N+1+1 by omega,Nat.pow_succ 32 (2*N+1),Nat.pow_succ 32 (2*i)]
  omega

theorem neatPacket (N : ℕ) : neat (packet N) :=
  fun p h => neatP N p h.1

theorem packet_point {i : ℕ} (hi : i ≤ N) : packet N (point N i) :=
  ⟨⟨i,rfl⟩,(point_strict N).monotone hi⟩

private theorem peak (N : ℕ) : 2*(point N N + 1) < 3*L N := by
  change 2*(L N + 32^(2*N+1) + 1) < 3*L N
  have h : L N = 32^(2*N+1) * 32 := by
    unfold L
    rw [show 2*(N+1) = 2*N+1+1 by omega,Nat.pow_succ]
  have := sixty N
  omega

theorem big_pair (a : P N p) (b : 2*p < q) :
    2*(point N N + 1) < p+q := by
  have := lower a
  have := peak N
  omega

theorem active_bound {i : ℕ} (hi : around (packet N) i) : i ≤ point N N + 1 := by
  rcases hi with h | ⟨k,h,rfl⟩
  · have := h.2
    omega
  · exact Nat.succ_le_succ h.2

theorem unique_pair {i j : ℕ} (y : P N p) (t : P N q)
    (a : P N i) (b : P N j) (eq : i+j=p+q) :
    (i=p ∧ j=q) ∨ (i=q ∧ j=p) := by
  have ha : label (P N) i := Or.inr a
  have hb : label (P N) j := Or.inr b
  have hy : label (P N) p := Or.inr y
  have ht : label (P N) q := Or.inr t
  have hz : label (P N) 0 := Or.inl rfl
  have same := sparse N [i,j,0,0,0,0] [p,q,0,0,0,0] (by simp) (by simp)
    (by simp [ha,hb,hz]) (by simp [hy,ht,hz]) (by simpa using eq)
  have hi : i ∈ ([p,q,0,0,0,0] : Multiset ℕ) := by rw [← same]; simp
  have := (neatP N i a).1
  simp at hi
  omega

end Erdos338.Four.Lens.Window
