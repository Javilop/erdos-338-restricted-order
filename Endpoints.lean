import Priority

/-! A sparse exact test. It is enough to check vertex a in the contexts
containing every upper endpoint of a proper progression centred at a. -/
namespace Erdos338.Trades
open Multiset

def Forced (A : Set ℕ) (a : ℕ) (c : Multiset ℕ) : Prop :=
  ∀ x y, properPair A a x y → y ∈ c

theorem two_minimal {p q : Multiset ℕ} (size : p.card = 2)
    (dis : Apart p q) : Irreducible p q := by
  intro r hr s hs b
  have le := card_le_card hr
  by_contra! h
  have er : r.card = 1 := by omega
  have es : s.card = 1 := b.1.symm.trans er
  obtain ⟨x,rfl⟩ := card_eq_one.mp er
  obtain ⟨y,rfl⟩ := card_eq_one.mp es
  have eq : x = y := by simpa using b.2
  subst y
  exact dis x (mem_of_le hs (by simp)) (mem_of_le hr (by simp))

theorem endpoint {A : Set ℕ} {a x y h : ℕ} {c : Multiset ℕ} (ha : a ∈ A)
    (hc : c.card + 2 = h) (e : properPair A a x y) (free : y ∉ c) :
    Covers A h a c := by
  obtain ⟨ax,ay,xa,ya,eq⟩ := e
  have ap : a ∈ alphabet A := Set.mem_insert_of_mem _ ha
  have d : Apart (pair a) (x ::ₘ y ::ₘ 0) := by
    intro b hb
    simp [pair] at *
    rcases hb with rfl|rfl <;> omega
  have card : (pair a).card = 2 := by simp [pair]
  refine ⟨pair a,x ::ₘ y ::ₘ 0,
    ⟨?_,?_,by omega,by omega,d,⟨by simp [pair],by simp [pair,eq]⟩,two_minimal card d⟩,
    by simp [pair],req.mpr ?_,?_⟩
  · simpa [pair] using ap
  · simpa using And.intro ax ay
  · exact le_iff_count.mpr fun b => by rw [count_add]; omega
  · intro b hb bh
    simp at hb
    have by' : b = y := by omega
    subst b
    exact ⟨by simp [(xa.trans ya).ne,(xa.trans ya).ne'],free⟩

def SparseRule (A : Set ℕ) (h : ℕ) : Prop :=
  ∃ N : ℕ, ∀ a ∈ A, 0 < a → ∀ c : Multiset ℕ, c.card + 2 = h →
    (∀ x ∈ c, x ∈ alphabet A) → (N ≤ a ∨ ∃ x ∈ c, N ≤ x) →
      Forced A a c → Covers A h a c

theorem prune (A : Set ℕ) (h : ℕ) : Rule A h ↔ SparseRule A h := by
  constructor
  · rintro ⟨N,t⟩
    exact ⟨N,fun a ha hp c hc hm hl _ => t a ha hp c hc hm hl⟩
  rintro ⟨N,t⟩
  refine ⟨N,?_⟩
  intro a ha hp c hc hm hl
  by_cases f : Forced A a c
  · exact t a ha hp c hc hm hl f
  unfold Forced at f
  push Not at f
  obtain ⟨x,y,e,hy⟩ := f
  exact endpoint ha hc e hy

theorem sparse_exact {A : Set ℕ} {h : ℕ} (ho : HasOrder A h) :
    HasRestrictedOrder A h ↔ SparseRule A h :=
  (exact_rule ho).trans (prune _ _)

def answer (A : Set ℕ) : Prop :=
  ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧ SparseRule A h

theorem eq_order (A : Set ℕ) (ho : ∃ h, HasOrder A h) :
    restrictedOrder A = basisOrder A ↔ answer A := by
  rw [relation_test A ho]
  constructor
  · rintro ⟨h,hh,lo,t⟩
    exact ⟨h,hh,lo,(sparse_exact hh).mp ((locked_iff hh).mpr t)⟩
  · rintro ⟨h,hh,lo,t⟩
    exact ⟨h,hh,lo,(locked_iff hh).mp ((sparse_exact hh).mpr t)⟩

end Erdos338.Trades
