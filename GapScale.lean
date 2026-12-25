import Spikes

/-! The two local orders of a gap. The arithmetic interval lemmas and
    triC used below are those of Rahim Iqbal, Erdos338.EqOrderObstruction. -/
noncomputable section
namespace Erdos338.Rank

def ord (b : ℕ) := b / 2 + 2
def sep (b : ℕ) := (b+1) / 2 + 2

def padding (b : ℕ) :=
  if sep b = ord b then triC (ord b) else 0

def large (s l : ℕ) :=
  (s+5) * l + (s+5)^2 + (s+5) * (s+5)^2 + l + (s+5) + 1

def left : ℕ → ℕ
  | 0 => 1
  | s+1 => (s+5) * large s (left s) + 1

def scale (s : ℕ) := large s (left s)
def lower (s b : ℕ) := scale s + padding b
def target (s b : ℕ) := ord b * scale s

theorem large_left (s : ℕ) : left s + (s+5) < scale s := by
  unfold scale large
  omega

theorem left_step (s : ℕ) : left (s+1) = (s+5)*scale s + 1 := rfl

theorem left_strict : StrictMono left := by
  apply strictMono_nat_of_lt_succ
  intro s
  rw [left_step]
  have h := large_left s
  have hh : scale s ≤ (s+5)*scale s := Nat.le_mul_of_pos_left _ (by omega)
  omega

theorem scale_index (s : ℕ) : s < scale s := by
  have := large_left s
  omega

theorem gap_end {s b : ℕ} (hb : b ≤ s+1) : target s b < left (s+1) := by
  rw [left_step, target]
  have h : ord b ≤ s+5 := by unfold ord; omega
  exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _ h)

theorem scale_target (s b : ℕ) : scale s ≤ target s b :=
  Nat.le_mul_of_pos_left _ (by unfold ord; omega)

theorem gap_small {s b : ℕ} (hb : b ≤ s+1) :
    sep b * left s + triC (sep b) ≤ scale s := by
  have he : sep b ≤ s+5 := by unfold sep; omega
  have ht := (triC_le_sq (sep b)).trans (Nat.pow_le_pow_left he 2)
  have hl := Nat.mul_le_mul_right (left s) he
  unfold scale large
  omega

theorem ordinary_limit {s b : ℕ} (hb : b ≤ s+1) :
    (ord b-1) * lower s b < target s b := by
  have hc : ord b ≤ s+5 := by unfold ord; omega
  have hp : padding b ≤ (s+5)^2 := by
    unfold padding
    split
    · exact (triC_le_sq _).trans (Nat.pow_le_pow_left hc 2)
    exact Nat.zero_le _
  have he : (ord b-1) * padding b ≤ (s+5)*(s+5)^2 :=
    Nat.mul_le_mul (by omega) hp
  have hg : (s+5)*(s+5)^2 < scale s := by unfold scale large; omega
  have ht : ord b - 1 + 1 = ord b := by unfold ord; omega
  have hx : (ord b-1) * scale s + scale s = target s b := by
    rw [← Nat.succ_mul, target, show (ord b-1).succ = ord b from ht]
  rw [lower, Nat.mul_add]
  omega

theorem distinct_limit {s b : ℕ} (hb : b ≤ s+1) :
    target s b + triC (sep b) ≤ sep b * lower s b := by
  rw [target, lower, Nat.mul_add]
  by_cases h : sep b = ord b
  · have hh : padding b = triC (ord b) := by simp [padding,h]
    rw [hh,h]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by unfold ord; omega)) _
  have h1 : sep b = ord b + 1 := by unfold sep ord at *; omega
  have he := gap_small hb
  have hx : sep b * scale s = ord b * scale s + scale s := by rw [h1,Nat.succ_mul]
  omega

theorem tri_positive (b : ℕ) : 0 < triC (ord b) := by
  rw [ord, triC_succ]
  omega

end Erdos338.Rank
