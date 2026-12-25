import ScalePressure
import ScaleSupply
import OverlapLaw

/-! A fixed sequence of active inputs violates the group criterion at every arity. -/
set_option autoImplicit false
namespace Erdos338.Overlap.Scales
open Finset

variable {A : Set ℕ} {d : ℕ → ℕ} {J I : Finset ℕ}
    {k : ℕ} {G : Finset (Finset ℕ)} {φ : Finset ℕ → Finset ℕ} {Y : ℕ → Multiset ℕ}

def triples (d : ℕ → ℕ) (i : ℕ) : Multiset ℕ :=
  4^(d i) ::ₘ 4^(d i) ::ₘ 4^(d i) ::ₘ 0

theorem triple_weight (d : ℕ → ℕ) (i : ℕ) : mass 0 (triples d) i = weight d i := by
  simp [mass,triples,weight]
  omega

theorem triple_flower (inc : StrictMono d) (power : ∀ i ∈ I, 4^(d i) ∈ A) :
    Flower A 4 0 (triples d) I := by
  have mem (i a : ℕ) : a ∈ triples d i ↔ a = 4^(d i) := by simp [triples]
  refine ⟨by simp,?_,by simp [triples],by simp [triples],by simp,?_⟩
  · intro i p a h
    rw [(mem i a).mp h]
    exact ⟨power i p,Nat.pow_pos (by decide)⟩
  intro i _ j _ ne a p q
  have e := ((mem i a).mp p).symm.trans ((mem j a).mp q)
  rcases lt_or_gt_of_ne ne with l|l
  · exact e.not_lt (Nat.pow_lt_pow_right (by decide) (inc l))
  exact e.symm.not_lt (Nat.pow_lt_pow_right (by decide) (inc l))

theorem triple_active (A : Set ℕ) (d : ℕ → ℕ) (i : ℕ) : active A 4 0 (triples d i) := by
  rintro ⟨C,_,_,nd,_⟩
  have := Multiset.nodup_of_le (Multiset.le_add_left _ _) nd
  simp [triples] at this

/-- Only the budget and the group conditions are needed. There is no
restriction on the fraction of input rows used, or on cancellation. -/
theorem excludes_match (ok : Aligned A) (inc : StrictMono d) (power : ∀ i ∈ I, 4^(d i) ∈ A)
    (pos : 0 < k) {c : ℕ → Fin 4} :
    ¬ OverlapMatch A 4 k 0 (triples d) I Y J c G φ := by
  intro w
  let B := J.filter (fun i => 0 < offset Y c i)
  have size : 2*B.card ≤ J.card := by
    refine le_trans (Nat.mul_le_mul_left _ ?_) w.budget
    unfold B
    rw [card_filter]
    exact sum_le_sum fun i _ => by split <;> omega
  have clean (i : ℕ) (h : i ∈ J \ B) :
      (∀ a ∈ Y i, a ∈ A) ∧ (Y i).Nodup ∧ (Y i).card ≤ 4 := by
    obtain ⟨r,n⟩ := mem_sdiff.mp h
    have low : ¬ 0 < offset Y c i := fun e => n (mem_filter.mpr ⟨r,e⟩)
    obtain ⟨a,b⟩ := w.output i r
    refine ⟨a,Multiset.toFinset_card_eq_card_iff_nodup.mp ?_,b⟩
    have := card_image_le (s:=(Y i).toFinset) (f:=c)
    have := Multiset.toFinset_card_le (Y i)
    unfold offset at low
    omega
  have eq (e : Finset ℕ) (p : e ∈ G) :
      (∑ i ∈ φ e, weight d i) = ∑ i ∈ e, (Y i).sum := by
    simpa only [triple_weight] using w.sums e p
  apply w.dense.not_ge
  exact packing_bound ok inc power pos w.length (filter_subset _ _) size clean w.sub w.into
    w.injective (fun e p => by rw [eq e p]) (fun e p _ => by rw [eq e p]; omega)

/-- A single ladder of scales works for all input lengths and all arities. -/
theorem excludes_reaches (ok : Aligned A) (inc : StrictMono d)
    (power : ∀ i, 4^(d i) ∈ A) (pos : 0 < k) : ¬ reaches A 4 k := by
  rintro ⟨n,h⟩
  have p := fun i (_ : i ∈ range n) => power i
  obtain ⟨Y,J,c,G,φ,m⟩ := h (range n) (by simp) _ _ (triple_flower inc p)
    (fun i _ => triple_active A d i)
  exact excludes_match ok inc p pos m

/-- Only ordinary representations of pure powers are used in extracting the ladder. -/
theorem basis_obstruction (ok : Aligned A) (ho : HasOrder A 4) (pos : 0 < k) :
    ¬ reaches A 4 k := by
  obtain ⟨_,_,inc,power,_⟩ := ladder ok ho
  exact excludes_reaches ok inc power pos

/-- The concrete square test uses the progression 1,4,16,... itself. -/
theorem squares_obstruction (pos : 0 < k) :
    ¬ reaches {a : ℕ | ∃ n : ℕ, 0 < n ∧ a = n^2} 4 k := by
  refine excludes_reaches (d:=id) (square_aligned ?_) strictMono_id ?_ pos
  · rintro a ⟨n,_,h⟩
    exact ⟨n,h⟩
  intro i
  refine ⟨2^i,Nat.pow_pos (by decide),?_⟩
  change 4^i = _
  rw [← Nat.pow_mul,Nat.mul_comm i,Nat.pow_mul]

end Erdos338.Overlap.Scales
