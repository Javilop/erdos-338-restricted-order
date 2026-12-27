import BinaryQueries

/-! Exact enumeration of the primitive reduced prefixes through 11.
The proof of query correctness in BinaryQueries is independent of this
enumeration. Deduplication is done separately for each first coefficient. -/

namespace Erdos338.Binary
set_option autoImplicit false

private def groupValues (a : ℕ) : List (List ℕ) :=
  (List.range (a+1)).flatMap fun (b : ℕ) =>
    ((List.range 13).filter fun (c : ℕ) =>
      decide (a ≤ c ∧ Int.gcd (Int.gcd a b) c = 1)).map fun (c : ℕ) =>
        visible a b c 11

private def groupPrefixes (a : ℕ) := (groupValues a).eraseDups

def allPrefixes : List (List ℕ) := (List.range' 1 12).flatMap groupPrefixes

/-- Of the 148 distinct possible prefixes, exactly six belong to the table. -/
theorem prefix_count : allPrefixes.length = 148 ∧ allPrefixes.Nodup ∧
    (allPrefixes.filter rows.contains).length = 6 := by
  decide +kernel

private theorem primitive_gcd {a b c : ℤ} (ha : 0 < a) :
    Primitive a b c ↔ Int.gcd (Int.gcd a b) c = 1 := by
  constructor
  · intro p
    have hab := Int.gcd_pos_of_ne_zero_left b ha.ne'
    have h := Int.gcd_pos_of_ne_zero_left c
      (show (Int.gcd a b : ℤ) ≠ 0 by omega)
    have hg := Int.gcd_dvd_left (Int.gcd a b) c
    have h1 := p _ (by omega)
      (Int.dvd_trans hg (Int.gcd_dvd_left a b))
      (Int.dvd_trans hg (Int.gcd_dvd_right a b))
      (Int.gcd_dvd_right (Int.gcd a b) c)
    omega
  · intro g d hd da db dc
    have h : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hd.le
    have h1 := Int.dvd_gcd (c := d.toNat)
      (show (d.toNat : ℤ) ∣ a by rwa [h])
      (show (d.toNat : ℤ) ∣ b by rwa [h])
    have h2 := Int.dvd_gcd (Int.ofNat_dvd.mpr h1)
      (show (d.toNat : ℤ) ∣ c by rwa [h])
    rw [g] at h2
    have : d.toNat ≤ 1 := Nat.le_of_dvd (by decide) h2
    omega

/-- This list describes exactly the possible prefixes of reduced
primitive forms, in both directions. -/
theorem prefix_universe (l : List ℕ) :
    l ∈ allPrefixes ↔
      ∃ a b c, Reduced a b c ∧ Primitive a b c ∧ initial (values a b c) 11 = l := by
  simp only [allPrefixes, groupPrefixes, groupValues, List.mem_flatMap, List.mem_range',
    List.mem_eraseDups, List.mem_range, List.mem_map, List.mem_filter, decide_eq_true_iff]
  constructor
  · rintro ⟨a, ⟨i,hi,hai⟩, b, hb, c, ⟨hc, hac, g⟩, he⟩
    have h : Reduced a b c := by unfold Reduced; omega
    exact ⟨_,_,_,h,(primitive_gcd h.1).mpr g,(read_box h le_rfl).trans he⟩
  · rintro ⟨x,y,z,hr,hp,he⟩
    obtain ⟨d,e,f,r,p,hf,t⟩ := prefix_representative hr hp
    have g := (primitive_gcd r.1).mp p
    obtain ⟨hd,hde,hed,hdf⟩ := r
    refine ⟨d.toNat, ⟨(d-1).toNat, by omega, by omega⟩, e.toNat, by omega, f.toNat,
      ⟨by omega, by omega, ?_⟩, ?_⟩
    · simpa only [Int.toNat_of_nonneg hd.le, Int.toNat_of_nonneg hde,
        Int.toNat_of_nonneg (hd.le.trans hdf)] using g
    · rw [Int.toNat_of_nonneg hd.le, Int.toNat_of_nonneg hde,
        Int.toNat_of_nonneg (hd.le.trans hdf)]
      exact t.symm.trans he

end Erdos338.Binary
