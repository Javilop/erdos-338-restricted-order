import LensTags
import LensForce
import LensNegative

/-! The numerical test and its two implications. The local positive statement
uses no separation or finiteness hypothesis. Even the second column may
be arbitrary. -/
set_option autoImplicit false
namespace Erdos338.Four.Lens
variable {P Q H : ℕ → Prop} {N r : ℕ} {x : ℕ → ℕ}

theorem supply (c : Columns P Q H) : Supply (basis P Q H) P Q H := by
  refine ⟨?_,?_,?_⟩
  · intro n hn
    exact route c hn
  · intro i hi hp hh
    exact atP c hi hp hh
  · intro i p q
    exact atQ c (Nat.pos_of_ne_zero (fun e => c.p0 (e ▸ p))) q (c.ph _ p)

/-- A finite section of the matrix forces the graph, even on a prefix
belonging to a basis of restricted order four. -/
theorem local_force (c : Columns P Q H) (e : allEven P) (s : safe P)
    (mat : sectionBound P Q H N r) (inc : StrictMono x)
    (hits : ∀ i < 2*r+5, collision (basis P Q H) 3 (x i))
    (cap : ∀ i < 2*r+5, x i ≤ row N) :
    tetrahedron (basis P Q H) 3 x (2*r+5) :=
  prefix_game (supply c) e s mat inc hits cap

/-- Uniform bound on the number of input labels. -/
theorem force (c : Columns P Q H) (e : allEven P) (s : safe P)
    (mat : bound P Q H r) (inc : StrictMono x)
    (hits : ∀ i < 2*r+5, collision (basis P Q H) 3 (x i)) :
    tetrahedron (basis P Q H) 3 x (2*r+5) :=
  all_game (supply c) e s mat inc hits

theorem read (c : Columns P Q H) :
    criterion (basis P Q H) ↔ ∃ r, bound P Q H r := by
  obtain ⟨p,q,h⟩ := columns c
  rw [criterion,p,q,h]

/-- Equality is obtained through the four-vertex implication. -/
theorem positive (c : Columns P Q H) (e : allEven P) (s : safe P)
    (fin : ∃ K, ∀ i, H i → i ≤ K) (h : criterion (basis P Q H)) :
    restrictedOrder (basis P Q H) = 3 := by
  obtain ⟨r,rank⟩ := (read c).mp h
  have g : test (basis P Q H) 3 := ⟨2*r+5, fun _ inc hits => force c e s rank inc hits⟩
  have tail := Four.backward (ordinary c fin) g
  have low := ordinary_le_restricted (basis P Q H)
  rw [least c fin] at low
  exact le_antisymm (by simpa using restrictedOrder_le tail) low

/-- Only this direction requires a restriction on long coincidences. -/
theorem negative (c : Columns P Q H) (s : uniqueSix P) (sep : separated P Q)
    (fin : ∃ K, ∀ i, H i → i ≤ K) (h : ¬criterion (basis P Q H)) :
    restrictedOrder (basis P Q H) = 4 := by
  apply different (four c)
  intro M
  obtain ⟨t,mt,pt,qt⟩ := late_meet s sep fin (mt (read c).mpr h) M
  exact ⟨row t,by unfold row; omega, fails c pt qt⟩

theorem decision (c : Columns P Q H) (e : allEven P) (s : uniqueSix P)
    (sep : separated P Q) (fin : ∃ K, ∀ i, H i → i ≤ K) :
    basisOrder (basis P Q H) = 3 ∧
    (restrictedOrder (basis P Q H) = basisOrder (basis P Q H) ↔
      criterion (basis P Q H)) ∧
    (¬criterion (basis P Q H) → restrictedOrder (basis P Q H) = 4) := by
  refine ⟨least c fin,⟨?_,?_⟩,negative c s sep fin⟩
  · intro eq
    by_contra bad
    rw [least c fin,negative c s sep fin bad] at eq
    exact (by decide : (4 : ℕ∞) ≠ 3) eq
  · exact fun h => (positive c e (safe_of_six s) fin h).trans (least c fin).symm

end Erdos338.Four.Lens
