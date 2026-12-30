import ShiftData

/-!
The three upper rows make every complementary reflection positive.
For four rows, a reflected primary obstruction would express the sum
of four different indices as two copies of a pair. With initial label
two, the residue of the reflected value already suffices.
-/
set_option autoImplicit false
namespace Erdos338.Four.Pair.Shift

variable {R Q : ℕ → Prop} {x : ℕ → ℕ} {i j k l m p q r s : ℕ}

private theorem notTwicePair (hR : B4 R)
    (hp : R p) (hq : R q) (hr : R r) (hs : R s)
    (pq : p < q) (qr : q < r) {u v : ℕ} (hu : R u) (hv : R v) :
    p + q + (r + s) ≠ u + v + (u + v) := by
  intro eq
  have hit (t : ℕ) (ht : t ∈ [p,q,r,s]) : t = u ∨ t = v := by
    have pos := List.count_pos_iff.mpr ht
    rw [hR hp hq hr hs hu hv hu hv eq t] at pos
    have mem : t = u ∨ t = v ∨ t = u ∨ t = v := by
      simpa only [List.mem_cons, List.not_mem_nil, or_false] using
        List.count_pos_iff.mp pos
    omega
  have a := hit p (by simp)
  have b := hit q (by simp)
  have c := hit r (by simp)
  omega

private theorem served {n : ℕ} (lo : 3 ≤ n)
    (avoid : ∀ t, R t → n ≠ line t) :
    n ∈ resSumset (basis R Q (fun _ => False) (fun _ => False)) 3 := by
  rcases rows R Q (fun _ => False) (fun _ => False) n lo with ok | ⟨t,ht,eq⟩
  · exact ok
  · rw [eq]
    exact primary ht (Or.inl (fun h => avoid t h eq))

private theorem complementary {A : Set ℕ} {z : ℕ} (inc : StrictMono x)
    (ij : i < j) (jk : j < k) (kl : k < l) (lm : l < m)
    (sum : 2*z = x i + x j + x k + x l) (lo : x l + 3 ≤ z)
    (good : ∀ n, n ≤ x l → (n = x i ∨ n = x j ∨ n = x k ∨ n = x l) →
      z-n ∈ resSumset A 3) : tetrahedron A 3 x m := by
  have a := inc ij
  have b := inc jk
  have c := inc kl
  refine ⟨z-x l,z-x k,z-x j,z-x i,by omega,by omega,by omega,
    good _ le_rfl (by omega),good _ (by omega) (by omega),
    good _ (by omega) (by omega),good _ (by omega) (by omega),
    ⟨i,j,ij,by omega,by omega⟩,⟨i,k,by omega,by omega,by omega⟩,
    ⟨i,l,by omega,lm,by omega⟩,⟨j,k,jk,by omega,by omega⟩,
    ⟨j,l,by omega,lm,by omega⟩,⟨k,l,kl,lm,by omega⟩⟩

/-- Reflect the four labels, allowing either two or another row at the bottom. -/
theorem reflect {R Q : ℕ → Prop} (hp : B4 R) {x : ℕ → ℕ} (inc : StrictMono x)
    {i j k l m p q r : ℕ}
    (ij : i < j) (jk : j < k) (kl : k < l) (lm : l < m)
    (first : x i = 2 ∨ ∃ s, R s ∧ x i = line s)
    (pj : R p) (qk : R q) (rl : R r)
    (ej : x j = line p) (ek : x k = line q) (el : x l = line r)
    (close : r ≤ p+q) :
    tetrahedron (basis R Q (fun _ => False) (fun _ => False)) 3 x m := by
  have inc₁ := inc jk
  have inc₂ := inc kl
  unfold line at ej ek el
  rcases first with hi | ⟨s,hs,hi⟩
  · let z := 60*(p+q+r)+22
    have sum : 2*z = x i + x j + x k + x l := by unfold z; omega
    have lo : x l + 3 ≤ z := by omega
    apply complementary inc ij jk kl lm sum lo
    intro n bound which
    apply served (by omega)
    intro t _
    unfold line
    omega
  · unfold line at hi
    let z := 60*(p+q+r+s)+28
    have sum : 2*z = x i + x j + x k + x l := by unfold z; omega
    have lo : x l + 3 ≤ z := by omega
    apply complementary inc ij jk kl lm sum lo
    intro n bound which
    apply served (by omega)
    intro t ht bad
    unfold line at bad
    have no {v : ℕ} (hv : R v) := notTwicePair hp pj qk rl hs (by omega) (by omega) ht hv
    rcases which with h|h|h|h
    · exact no hs (by omega)
    · exact no pj (by omega)
    · exact no qk (by omega)
    · exact no rl (by omega)

end Erdos338.Four.Pair.Shift
