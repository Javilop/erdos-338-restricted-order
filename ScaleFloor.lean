import ScaleAlphabet

/-! The least weight of a clean row with a specified leading residue. -/
set_option autoImplicit false
namespace Erdos338.Overlap.Scales
open Finset

variable {A : Set ℕ} {S : Multiset ℕ} {c q r n : ℕ}

/-- Distinct positive symbols in one residue class modulo eight cost at least
1 + 9 + ... + (8n - 7) in n slots. -/
theorem separated_cost (cpos : c%2 = 1) (u : ∀ a ∈ S, a%8 = c)
    (nd : S.Nodup) (sz : S.card = n) : 4*n*n ≤ S.sum + 3*n := by
  induction n generalizing S with
  | zero => simp
  | succ n ih =>
    have ne := Multiset.toFinset_nonempty.mpr (Multiset.card_pos.mp (by omega : 0 < S.card))
    let a := S.toFinset.max' ne
    have mem : a ∈ S := Multiset.mem_toFinset.mp (S.toFinset.max'_mem ne)
    have ra := u a mem
    let T := S.erase a
    have card : T.card = n := by rw [Multiset.card_erase_of_mem mem,sz]; rfl
    have good : T.Nodup := nd.erase _
    have apart : a ∉ T := (Multiset.nodup_cons.mp
      (show (a ::ₘ T).Nodup by simpa only [T,Multiset.cons_erase mem] using nd)).1
    have sub : ∀ j ∈ T, j ∈ S := fun _ h => Multiset.mem_of_mem_erase h
    have r : ∀ j ∈ T, j%8 = c := fun j h => u j (sub j h)
    have inj : Set.InjOn (fun i : ℕ => i/8) T.toFinset := by
      intro i p j b h
      have := r i (Multiset.mem_toFinset.mp p)
      have := r j (Multiset.mem_toFinset.mp b)
      dsimp only at h
      omega
    have into : Set.MapsTo (fun i : ℕ => i/8) T.toFinset (range (a/8)) := by
      intro i p
      have m := Multiset.mem_toFinset.mp p
      have ne : i ≠ a := fun e => apart (e ▸ m)
      have le : i ≤ a := le_max' _ _ (Multiset.mem_toFinset.mpr (sub i m))
      have := r i m
      exact mem_range.mpr (by dsimp only; omega)
    have limit := card_le_card_of_injOn _ into inj
    rw [Multiset.toFinset_card_of_nodup good,card,card_range] at limit
    have last : 1 + 8*n ≤ a := by omega
    have first := ih r good card
    have s : a + T.sum = S.sum := by rw [← Multiset.sum_cons, Multiset.cons_erase mem]
    rw [Nat.mul_succ,Nat.mul_succ,Nat.add_mul]
    omega

/-- At the target layer there must be three units, all congruent to one. -/
theorem three_units (ok : Aligned A) (power : 4^r ∈ A) (a : Layer A r S)
    (nd : S.Nodup) (sz : S.card ≤ 4) (rem : S.sum%4 = 3) : 27 ≤ S.sum := by
  obtain ⟨c,D,U,_,eq,d,u,v⟩ := split_layer ok a
  obtain rfl : c = 1 := v power
  subst S
  rw [Multiset.card_add] at sz
  rw [Multiset.sum_add] at rem ⊢
  have zero : D.sum%4 = 0 := by simpa [Nat.ModEq] using uniform_sum d
  have units := uniform_sum u
  unfold Nat.ModEq at units
  rw [Nat.mul_one] at units
  have cu : U.card = 3 := by omega
  have clean : U.Nodup := Multiset.nodup_of_le (Multiset.le_add_left _ _) nd
  have := separated_cost (by decide : 1%2 = 1) u clean cu
  omega

/-- Descend to the target layer unless all four symbols are consumed one layer
earlier. In that case the sum there is at least 52, and the prescribed residue
raises the normalized bound from 13 to 15. -/
theorem layer_cost (ok : Aligned A) (power : 4^(r+n) ∈ A)
    (a : Layer A r S) (nd : S.Nodup) (sz : S.card ≤ 4)
    (eq : S.sum = 4^n * q) (rem : q%4 = 3) : 15 ≤ q := by
  induction n generalizing r S with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at eq
    subst q
    exact le_trans (by decide) (three_units ok power a nd sz rem)
  | succ n ih =>
    rw [Nat.pow_succ',Nat.mul_assoc] at eq
    rcases four_carry ok a sz (by omega) with d|⟨size,res,c,p,u⟩
    · obtain ⟨T,lay,num,total,preserve⟩ := divide_layer a d
      have pow : 4^(r+1+n) ∈ A := by rwa [show r+1+n = r+n.succ by omega]
      exact ih pow lay (preserve nd) (num.le.trans sz) (by omega)
    have min := separated_cost p u nd size
    cases n with
    | zero => simp only [Nat.pow_zero,Nat.one_mul] at eq; omega
    | succ n => rw [Nat.pow_succ',Nat.mul_assoc] at eq; omega

/-- A row of at most four distinct symbols with total congruent to 3D
modulo 4D has cost at least 15D whenever the power D belongs to A. -/
theorem residue_floor (ok : Aligned A) (power : 4^r ∈ A)
    (a : ∀ x ∈ S, x ∈ A) (nd : S.Nodup) (sz : S.card ≤ 4)
    (res : S.sum ≡ 3*4^r [MOD 4*4^r]) : 15*4^r ≤ S.sum := by
  have d : 4^r ∣ S.sum :=
    Nat.modEq_zero_iff_dvd.mp ((res.of_dvd (dvd_mul_left _ _)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)))
  obtain ⟨q,h⟩ := d
  rw [h, Nat.mul_comm 3, Nat.mul_comm 4] at res
  have rem : q%4 = 3 := Nat.ModEq.mul_left_cancel' (Nat.pow_pos (by decide : 0 < 4)).ne' res
  have lay : Layer A 0 S := by simpa [Layer] using a
  have bound := layer_cost ok (r:=0) (n:=r) (by simpa using power) lay nd sz h rem
  rw [h,Nat.mul_comm 15]
  exact Nat.mul_le_mul_left _ bound

end Erdos338.Overlap.Scales
