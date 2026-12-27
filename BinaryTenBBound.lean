import BinaryTenBRows2

/-! A primitive input cannot lie on a direction of smaller norm. -/
namespace Erdos338.Binary.TenB
set_option autoImplicit false
variable {n : ℤ} {x v : V}

private theorem all_zero {t : ℤ} (h : ∀ k : ℕ, (3:ℤ)^(k+1) ∣ t) : t = 0 := by
  by_contra ht
  have hh := Int.natAbs_dvd_natAbs.mpr (h t.natAbs)
  rw [Int.natAbs_pow] at hh
  have lt := Nat.lt_pow_self (n:=t.natAbs+1) (by decide : 1 < (3:ℤ).natAbs)
  exact (not_lt_of_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr ht) hh))
    ((Nat.lt_succ_self _).trans lt)

private theorem component (h : ∀ k : ℕ, Near (3^(k+1)) x v)
    (u : V) (hu : dot v u=1) (p : V → ℤ)
    (linear : ∀ a X b Y, p (mix a X b Y) = a*p X+b*p Y) :
    p x = dot x u * p v := by
  apply sub_eq_zero.mp
  apply all_zero
  intro k
  obtain ⟨l,E,he⟩ := h k
  refine ⟨p E-dot E u*p v,?_⟩
  rw [he,linear,dot_mix,hu]
  ring

theorem exclude (miss : Miss n x) (h5 : Near 5 x v) (h3 : Near 3 x v)
    (st : ∀ k : ℕ, Fixed n (3^(k+1)) v) (u : V) (hu : dot v u=1)
    (small : dot v v ≤ 19) : False := by
  have h (k : ℕ) := st k miss.2.1 h5 h3
  have a := component h u hu V.a (fun _ _ _ _ => rfl)
  have b := component h u hu V.b (fun _ _ _ _ => rfl)
  have c := component h u hu V.c (fun _ _ _ _ => rfl)
  have d := component h u hu V.d (fun _ _ _ _ => rfl)
  have e : dot x u ∣ 1 := miss.2.2.1 (dot x u) ⟨_,a⟩ ⟨_,b⟩ ⟨_,c⟩ ⟨_,d⟩
  have eq := miss.2.1.1
  have large := miss.2.2.2
  unfold dot at small eq
  rw [a,b,c,d] at eq
  have he := Nat.dvd_one.mp (Int.natAbs_dvd_natAbs.mpr e)
  rcases (show dot x u = 1 ∨ dot x u = -1 by omega) with he|he <;> rw [he] at eq <;> linarith

end Erdos338.Binary.TenB
