import BinarySpin

namespace Erdos338.Binary.Sphere
set_option autoImplicit false

private lemma plane_axis {k d : ℤ} (hd : 0 < d) (hk : 2*d < k) (x : Vec ℤ) (p : Test)
    (hp : p.1 ≠ 3 ∧ p.2 ≠ 3) :
    ∃ u : Vec ℤ, q u = 1 ∧ u 3 = 0 ∧ ¬k ∣ barrier d x u p := by
  obtain ⟨i,j⟩ := p
  obtain ⟨hi,hj⟩ : i ≠ 3 ∧ j ≠ 3 := hp
  by_cases e : i = j
  · refine ⟨axis i, axis_q i, by simp [axis,hi], ?_⟩
    simp only [barrier, e, axis, ite_true]
    intro h
    have := Int.le_of_dvd (by decide : (0 : ℤ) < 1) h
    omega
  by_cases h : k ∣ barrier d x (axis i) (i,j)
  · refine ⟨axis j, axis_q j, by simp [axis,hj], ?_⟩
    intro g
    have diff := dvd_sub h g
    have eq : barrier d x (axis i) (i,j) - barrier d x (axis j) (i,j) = 2*d := by
      simp only [barrier, valNum, e, Ne.symm e, axis, ite_false, ite_true]
      ring
    rw [eq] at diff
    exact (not_le_of_gt hk) (Int.le_of_dvd (by omega) diff)
  · exact ⟨axis i, axis_q i, by simp [axis,hi], h⟩

private lemma plane_prepare {A d : ℤ} (ha : 0 < A) (odd : IsCoprime A 2) (hd : 0 < d)
    (F : Finset Test) (valid : ∀ p ∈ F, p.1 ≠ 3 ∧ p.2 ≠ 3) : ∃ m : ℤ, 0 < m ∧ A ∣ m ∧ IsCoprime m 2 ∧
      ∀ x y : Vec ℤ, q y ≡ 1 [ZMOD A] → y 3 = 0 →
      ∃ z : Vec ℤ, q z ≡ 1 [ZMOD m] ∧ z 3 = 0 ∧ (∀ i, z i ≡ y i [ZMOD A]) ∧
        ∀ p ∈ F, ¬m ∣ barrier d x z p := by
  induction F using Finset.induction_on with
  | empty =>
    exact ⟨A, ha, dvd_refl _, odd, fun _ y hy ey =>
      ⟨y,hy,ey,fun _ => Int.ModEq.refl _, by simp⟩⟩
  | @insert p F _ ih =>
    obtain ⟨m, hm, ha', odd', supply⟩ := ih (fun l h => valid l (Finset.mem_insert_of_mem h))
    let k := 2*d*m + 1
    have hk : 2*d < k := by unfold k; nlinarith
    have co : IsCoprime m k := ⟨-(2*d),1, by unfold k; ring⟩
    have ko : IsCoprime k 2 := ⟨1,-(d*m), by unfold k; ring⟩
    refine ⟨m*k, mul_pos hm (by omega), dvd_mul_of_dvd_left ha' _,
      odd'.mul_left ko, ?_⟩
    intro x y hy ey
    obtain ⟨z,hz,ez,zy,safe⟩ := supply x y hy ey
    obtain ⟨u,hu,eu,ok⟩ := plane_axis hd hk x p (valid p (by simp))
    let w : Vec ℤ := fun i => k*z i + (1-k)*u i
    have wm (i : Fin 4) : w i ≡ z i [ZMOD m] := by
      exact Int.modEq_iff_dvd.mpr ⟨2*d*(u i - z i), by unfold w k; ring⟩
    have wk (i : Fin 4) : w i ≡ u i [ZMOD k] := by
      exact Int.modEq_iff_dvd.mpr ⟨u i - z i, by unfold w; ring⟩
    refine ⟨w, Int.modEq_iff_dvd.mpr (co.mul_dvd ((q_congr wm).trans hz).dvd ?_),
      by simp [w,ez,eu], fun i => (Int.ModEq.of_dvd ha' (wm i)).trans (zy i), ?_⟩
    · exact (hu ▸ q_congr wk : q w ≡ 1 [ZMOD k]).dvd
    intro l hl bad
    rcases Finset.mem_insert.mp hl with rfl|hl
    · exact ok ((barrier_congr _ wk).dvd_iff.mp (dvd_of_mul_left_dvd bad))
    · exact safe l hl ((barrier_congr _ wm).dvd_iff.mp (dvd_of_mul_right_dvd bad))

private def Plane := (Finset.univ : Finset Test).filter fun p => p.1 ≠ 3 ∧ p.2 ≠ 3

def DistinctThree (d : ℤ) (x y : Vec ℤ) : Prop :=
  (∀ i, i ≠ 3 → y i ≠ 0) ∧
  ∀ i j, i ≠ 3 → j ≠ 3 → valNum d x y i = valNum d x y j → i = j

theorem plane_lift {A d : ℤ} (ha : 0 < A) (odd : IsCoprime A 2) (hd : 0 < d) :
    ∃ m S : ℤ, 0 < m ∧ A ∣ m ∧ IsCoprime m 2 ∧ S ≡ 1 [ZMOD m] ∧ S ≡ 1 [ZMOD 2] ∧
      ∀ w : Vec ℤ, (∀ i, w i ≡ axis 0 i [ZMOD m]) → w 3 = 0 →
      ∀ x r : Vec ℤ, q r ≡ 1 [ZMOD A] → r 3 = 0 →
      ∃ y : Vec ℤ, q y = S^2*q w ∧ (∀ i, y i ≡ r i [ZMOD A]) ∧ y 3 = 0 ∧
        (∀ i, y i ≡ w i [ZMOD 2]) ∧ DistinctThree d x y := by
  obtain ⟨m, hm, am, om, prep⟩ :=
    plane_prepare ha odd hd Plane (fun _ h => (Finset.mem_filter.mp h).2)
  obtain ⟨s, hs, h2, lift⟩ := integral_spin hm om
  refine ⟨m,s,hm,am,om,hs,h2,?_⟩
  intro w hw hw3 x r hr hr3
  obtain ⟨z,hz,hz3,zr,good⟩ := prep x r hr hr3
  obtain ⟨y,hy,yz,y3,y2⟩ := lift w hw hw3 z hz hz3
  have avoids (i j : Fin 4) (hi : i ≠ 3) (hj : j ≠ 3) : barrier d x y (i,j) ≠ 0 := by
    intro he
    apply good (i,j) (by simp [Plane,hi,hj])
    apply (barrier_congr _ yz).dvd_iff.mp
    rw [he]
    exact dvd_zero m
  refine ⟨y,hy,fun i => (Int.ModEq.of_dvd am (yz i)).trans (zr i),y3,y2,?_,?_⟩
  · intro i hi
    simpa [barrier] using avoids i i hi hi
  · intro i j hi hj h
    by_contra e
    apply avoids i j hi hj
    simp [barrier, e, h]

end Erdos338.Binary.Sphere
