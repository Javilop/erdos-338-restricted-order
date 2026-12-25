import Endpoints
import Mathlib.Data.Finset.Max

/-!
Priority order on ordinary bags. Minimize excess multiplicities from the largest
label down, then prefer larger labels. All comparisons have finite support.
-/
namespace Erdos338.Trades
open Multiset

def Earlier (f g : ℕ → ℕ) : Prop :=
  ∃ a, f a < g a ∧ ∀ b, a < b → f b ≤ g b

theorem earlier_irrefl (f : ℕ → ℕ) : ¬ Earlier f f := by
  rintro ⟨a,h,_⟩
  exact h.false

theorem earlier_trans {f g h : ℕ → ℕ} (a : Earlier f g) (b : Earlier g h) :
    Earlier f h := by
  obtain ⟨x,hx,ax⟩ := a
  obtain ⟨y,hy,ay⟩ := b
  rcases lt_trichotomy x y with hxy|rfl|hyx
  · exact ⟨y,(ax y hxy).trans_lt hy,fun z hz => (ax z (hxy.trans hz)).trans (ay z hz)⟩
  · exact ⟨x,hx.trans hy,fun z hz => (ax z hz).trans (ay z hz)⟩
  · exact ⟨x,hx.trans_le (ay x hyx),fun z hz => (ax z hz).trans (ay z (hyx.trans hz))⟩

theorem first_difference {f g : ℕ → ℕ} {N : ℕ} (hb : ∀ i, N < i → f i = g i)
    (hne : f ≠ g) : ∃ a, f a ≠ g a ∧ ∀ b, a < b → f b = g b := by
  classical
  have ex : ∃ a, f a ≠ g a := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨a,ha⟩ := ex
  let S := (Finset.range (N+1)).filter (fun x => f x ≠ g x)
  have mem (x : ℕ) (hx : f x ≠ g x) : x ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by by_contra! hn; exact hx (hb _ (by omega))),hx⟩
  obtain ⟨m,hm,hl⟩ := Finset.exists_max_image S id ⟨a,mem a ha⟩
  exact ⟨m,(Finset.mem_filter.mp hm).2,fun b hb => by
    by_contra ne
    exact hb.not_ge (hl _ (mem _ ne))⟩

theorem first_strict {f g : ℕ → ℕ} {N : ℕ} (hb : ∀ i, N < i → f i = g i)
    (lt : Earlier f g) : ∃ a, f a < g a ∧ ∀ b, a < b → f b = g b := by
  have ne : f ≠ g := by rintro rfl; exact earlier_irrefl _ lt
  obtain ⟨a,ha,hh⟩ := first_difference hb ne
  rcases ha.lt_or_gt with h|h
  · exact ⟨a,h,hh⟩
  · have rev : Earlier g f := ⟨a,h,fun b h => (hh b h).ge⟩
    exact (earlier_irrefl _ (earlier_trans lt rev)).elim

def excess (u : Multiset ℕ) (x : ℕ) : ℕ := if x = 0 then 0 else u.count x - 1
def counts (u : Multiset ℕ) (x : ℕ) : ℕ := u.count x

def Better (v u : Multiset ℕ) : Prop :=
  Earlier (excess v) (excess u) ∨ (excess v = excess u ∧ Earlier (counts u) (counts v))

theorem better_trans {u v w : Multiset ℕ} (a : Better u v) (b : Better v w) : Better u w := by
  rcases a with a | ⟨ea,a⟩ <;> rcases b with b|⟨eb,b⟩
  · exact .inl (earlier_trans a b)
  · exact .inl (eb ▸ a)
  · exact .inl (ea.symm ▸ b)
  · exact .inr ⟨ea.trans eb,earlier_trans b a⟩

theorem better_irrefl (u : Multiset ℕ) : ¬ Better u u := by
  rintro (a|⟨_,a⟩) <;> exact earlier_irrefl _ a

theorem counts_bound (u v : Multiset ℕ) (x : ℕ) (hx : u.sum+v.sum < x) :
    counts u x = counts v x := by
  unfold counts
  have a : x ∉ u := fun h => by have := element_le h; omega
  have b : x ∉ v := fun h => by have := element_le h; omega
  rw [count_eq_zero.mpr a,count_eq_zero.mpr b]

theorem excess_bound (u v : Multiset ℕ) (x : ℕ) (hx : u.sum+v.sum < x) :
    excess u x = excess v x := by
  have h : u.count x = v.count x := counts_bound _ _ _ hx
  simp only [excess,h]

theorem better_total {u v : Multiset ℕ} (ne : u ≠ v) : Better u v ∨ Better v u := by
  by_cases he : excess u = excess v
  · have hc : counts u ≠ counts v := by
      intro h
      exact ne (le_antisymm (le_iff_count.mpr fun x => (congrFun h x).le)
        (le_iff_count.mpr fun x => (congrFun h x).ge))
    obtain ⟨a,ha,hh⟩ := first_difference (counts_bound u v) hc
    rcases ha.lt_or_gt with h|h
    · exact .inr (.inr ⟨he.symm,a,h,fun b hb => (hh b hb).le⟩)
    · exact .inl (.inr ⟨he,a,h,fun b hb => (hh b hb).ge⟩)
  · obtain ⟨a,ha,hh⟩ := first_difference (excess_bound u v) he
    rcases ha.lt_or_gt with h|h
    · exact .inl (.inl ⟨a,h,fun b hb => (hh b hb).le⟩)
    · exact .inr (.inl ⟨a,h,fun b hb => (hh b hb).ge⟩)

end Erdos338.Trades
