import LensTwinData

/-! Upper bounds for the two games. In the shifted example all mixed
weights are excluded by their residue. In the other example a prescribed
zero has an intervening positive address, so it crosses the middle cut. -/
set_option autoImplicit false
namespace Erdos338.Four.Lens.Twin

private theorem indexed (p : ℕ) (hp : P p) : ∃ i, p = point 3 i := by
  simp [P, basePoints] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact ⟨0, by decide +kernel⟩
  · exact ⟨1, by decide +kernel⟩
  · exact ⟨2, by decide +kernel⟩
  · exact ⟨3, by decide +kernel⟩

private theorem even_points : allEven P := by
  intro p hp
  obtain ⟨i,rfl⟩ := indexed p hp
  exact point_even 3 i

private theorem aligned {x : ℕ} (hx : label P x) : x % 32 = 0 := by
  simp [label, P, basePoints] at hx
  omega

private theorem limits {x : ℕ} (hx : P x) : 10^12 < x ∧ x < 2*10^12 := by
  simp [P, basePoints] at hx
  omega

theorem no_mark (y t : ℕ) : ¬ mark P P (holes 1) y t := by
  rintro ⟨py,pt,_,x,z,px,pz,_,yz,_,far | mixed⟩
  · have := limits py
    have := limits pt
    omega
  · obtain ⟨h,p,hh,hp,eq⟩ := mixed
    have off : h % 16 = 1 := by
      simp [holes, centres] at hh
      omega
    have ax := aligned px
    have ay := aligned (x := y) (Or.inr py)
    have az := aligned pz
    have at' := aligned (x := t) (Or.inr pt)
    have ap := aligned hp
    omega

theorem one_colour : bound P P (holes 1) 1 := by
  have ok : ∀ y t, mark P P (holes 1) y t → (0 : Fin 1) ≠ 0 :=
    fun y t h => (no_mark y t h).elim
  simpa only [Fintype.card_fin] using of_colouring (fun _ => (0 : Fin 1)) ok

theorem two_colours : bound P P (holes 0) 2 := by
  let c : ℕ → Fin 2 := fun y => if y ≤ 1099511660544 then 0 else 1
  have ok : ∀ y t, mark P P (holes 0) y t → c y ≠ c t := by
    rintro y t ⟨py,pt,_,x,z,_,pz,_,yz,zt,_⟩
    have cross : y ≤ 1099511660544 ∧ 1099511660544 < t := by
      simp [label, P, basePoints] at py pz pt
      omega
    simp [c, cross.1, Nat.not_le.mpr cross.2]
  simpa only [Fintype.card_fin] using of_colouring c ok

theorem top : sizeWorks 1 7 ∧ sizeWorks 0 9 := by
  have s := safe_of_six (digit_six indexed)
  exact ⟨fun _ inc hits => force (cols 1 (by decide)) even_points s one_colour inc hits,
    fun _ inc hits => force (cols 0 (by decide)) even_points s two_colours inc hits⟩

theorem orders (e : ℕ) (small : e ≤ 1) :
    basisOrder (A e) = 3 ∧ restrictedOrder (A e) = 3 := by
  have c := cols e small
  have fin : ∃ K, ∀ i, holes e i → i ≤ K := by
    refine ⟨1082348552209, ?_⟩
    intro i hi
    simp [holes, centres] at hi
    omega
  have matrix : ∃ r, bound P P (holes e) r := by
    rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
    · exact ⟨2, two_colours⟩
    · exact ⟨1, one_colour⟩
  exact ⟨least c fin, positive c even_points (safe_of_six (digit_six indexed))
    fin ((read c).mpr matrix)⟩

end Erdos338.Four.Lens.Twin
