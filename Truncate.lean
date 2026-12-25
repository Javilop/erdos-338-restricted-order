import Periods
import Mathlib.Data.Nat.Log

/-! A measurement made on a finite prefix. It only uses the two polynomial
    operations of multiplication and truncation modulo X^N. -/
noncomputable section
namespace Erdos338.Dilations
open Finset Polynomial
variable {A : Set ℕ} {h d N n : ℕ}

def compatible (A : Set ℕ) (h N d : ℕ) : Prop :=
  ∀ p ∈ frame (A ∩ Set.Iio N) h, ∃ q ∈ frame (A ∩ Set.Iio N) h,
    ∀ i < N, q.coeff i = (X ^ d * p).coeff i

open scoped Classical in
def degrees (A : Set ℕ) (h N : ℕ) :=
  (range N).filter (compatible A h N)

theorem mem_degrees :
    d ∈ degrees A h N ↔ d < N ∧ compatible A h N d := by
  classical
  simp [degrees]

theorem realize_prefix (hn : n < N) (hs : realized A h n) :
    realized (A ∩ Set.Iio N) h n := by
  obtain ⟨S, hA, hc, he⟩ := hs
  refine ⟨S, ?_, hc, he⟩
  intro x hx
  have hh : x ≤ ∑ a ∈ S, a := single_le_sum (f:=id) (fun _ _ => Nat.zero_le _) hx
  exact ⟨hA x hx, lt_of_le_of_lt (hh.trans he.le) hn⟩

theorem finite_shift (hs : shift A h d) : compatible A h N d := by
  intro p hp
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨t, ht, rfl⟩ := hp
    rw [product, move_mono]
    by_cases hn : d + level t < N
    · have hsmall (i : Fin h) : t i ∈ labels A h := by
        rcases ht i with hl|⟨hl, hm⟩
        · exact Or.inl hl
        exact Or.inr ⟨hl, hm.1⟩
      have hm := hs _ (row_mem hsmall)
      refine ⟨_, ?_, fun _ _ => rfl⟩
      rw [← mem_fiber]
      have hspan : monomial (d + level t) (row t) ∈ frame A h := hm
      suffices hh : ∀ p ∈ frame A h, p.coeff (d + level t) ∈
          fiber (A ∩ Set.Iio N) h (d + level t) by
        simpa using hh _ hspan
      intro p hp
      induction hp using Submodule.span_induction with
      | mem p hp =>
        obtain ⟨u, hu, rfl⟩ := hp
        rw [product]
        by_cases he : level u = d + level t
        · have hf (i : Fin h) : u i ∈ labels (A ∩ Set.Iio N) h := by
            rcases hu i with hl|⟨hl,hm⟩
            · exact Or.inl hl
            have hh : u i - h ≤ level u :=
              single_le_sum (f:=fun i => u i-h) (fun _ _ => Nat.zero_le _) (mem_univ i)
            exact Or.inr ⟨hl, hm, show u i - h < N by omega⟩
          rw [← he, coeff_monomial_same]
          exact row_mem hf
        · simp [coeff_monomial, he]
      | zero => simp
      | add x y _ _ hx hy =>
        rw [coeff_add]
        exact Submodule.add_mem _ hx hy
      | smul a x _ hx =>
        rw [AddMonoidAlgebra.coeff_smul_apply]
        exact Submodule.smul_mem _ _ hx
    · refine ⟨0, Submodule.zero_mem _, fun i hi => ?_⟩
      have he : d + level t ≠ i := by omega
      simp [coeff_monomial, he]
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨p,hp,he⟩ := hx
    obtain ⟨q,hq,hf⟩ := hy
    refine ⟨p+q, Submodule.add_mem _ hp hq, fun i hi => ?_⟩
    rw [mul_add, coeff_add, coeff_add, he i hi, hf i hi]
  | smul a x _ hx =>
    obtain ⟨p,hp,he⟩ := hx
    refine ⟨a • p, Submodule.smul_mem _ _ hp, fun i hi => ?_⟩
    rw [mul_smul_comm, AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_smul_apply,
      he i hi]

theorem transfer (hd : compatible A h N d) (hn : n+d < N)
    {v : Cell h} (hv : v ∈ fiber (A ∩ Set.Iio N) h n) :
    v ∈ fiber (A ∩ Set.Iio N) h (n+d) := by
  obtain ⟨q, hq, he⟩ := hd _ (mem_fiber.mp hv)
  have := coeff_mem hq (n+d)
  rwa [he _ hn, coeff_X_pow_mul, coeff_monomial_same] at this

end Erdos338.Dilations
