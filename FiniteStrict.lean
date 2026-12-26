import LimitStrict
import NoBoolean

/-!
For finite n take the first n sets of a monotone Fσ chain, with entry
parity opposite to n. A point that never enters is out, including at n=0.
The separation is witnessed by the same universal chain at every length.
-/
set_option autoImplicit false
noncomputable section
namespace Erdos338.Rank.Diagonal

def front (n : ℕ) (C : ℕ → Set Tape) : Set Tape :=
  {x | ∃ i < n, starts C x i ∧ i%2 ≠ n%2}

def D (n : ℕ) (A : Set Tape) : Prop :=
  ∃ C : ℕ → Set Tape, Monotone C ∧ (∀ i, Fsigma (C i)) ∧ A = front n C

variable {C W : ℕ → Set Tape} {n i j : ℕ} {x : Tape} {A : Set Tape}

theorem finite_formula (C : ℕ → Set Tape) (n : ℕ) :
    front n C = finiteDifference (fun i : Fin n => C i.val) := by
  ext x
  constructor
  · rintro ⟨i,hi,⟨u,v⟩,p⟩
    exact ⟨⟨i,hi⟩,p,u,fun k h => v k.val h⟩
  rintro ⟨i,p,u,v⟩
  refine ⟨i.val,i.isLt,⟨u,?_⟩,p⟩
  intro k hk
  exact v ⟨k,hk.trans i.isLt⟩ hk

theorem starts_unique (p : starts C x i) (q : starts C x j) : i=j := by
  rcases lt_trichotomy i j with u|u|u
  · exact (q.2 i u p.1).elim
  · exact u
  exact (p.2 j u q.1).elim

theorem same_start (h : ∀ i, x ∈ C i ↔ x ∈ W i) :
    starts C x i ↔ starts W x i := by
  constructor
  · rintro ⟨p,q⟩
    exact ⟨(h i).mp p,fun j l u => q j l ((h j).mpr u)⟩
  rintro ⟨p,q⟩
  exact ⟨(h i).mpr p,fun j l u => q j l ((h j).mp u)⟩

theorem front_positive (n : ℕ) : D n (front n universal) :=
  ⟨universal,universal_mono,universal_F,rfl⟩

theorem front_nondual (n : ℕ) : ¬ D n (front n universal)ᶜ := by
  rintro ⟨C,hm,hf,e⟩
  obtain ⟨x,h⟩ := match_chain hm hf
  have v : x ∈ front n universal ↔ x ∈ front n C := by
    constructor
    · rintro ⟨i,p,q,r⟩
      exact ⟨i,p,(same_start h).mp q,r⟩
    rintro ⟨i,p,q,r⟩
    exact ⟨i,p,(same_start h).mpr q,r⟩
  rw [← e] at v
  exact not_iff_self v.symm

theorem finite_preimage (h : D n A) {f : Tape → Tape} (hc : Continuous f) :
    D n (f ⁻¹' A) := by
  obtain ⟨C,hm,hf,rfl⟩ := h
  exact ⟨fun i => f ⁻¹' C i,fun _ _ lt => Set.preimage_mono (hm lt),
    fun _ => F_preimage (hf _) hc,rfl⟩

theorem lag_entry (C : ℕ → Set Tape) (x : Tape) (i : ℕ) :
    starts (lag C) x (i+1) ↔ starts C x i := by
  constructor
  · rintro ⟨p,q⟩
    exact ⟨p,fun j h => q (j+1) (by omega)⟩
  rintro ⟨p,q⟩
  refine ⟨p,?_⟩
  rintro (_|j) hj
  · simp [lag]
  exact q j (by omega)

theorem front_lag (n : ℕ) (C : ℕ → Set Tape) :
    front (n+1) (lag C) = front n C := by
  ext x
  constructor
  · rintro ⟨(_|i),p,q,r⟩
    · exact ((show x ∉ lag C 0 by simp [lag]) q.1).elim
    exact ⟨i,by omega,(lag_entry C x i).mp q,by omega⟩
  rintro ⟨i,p,q,r⟩
  exact ⟨i+1,by omega,(lag_entry C x i).mpr q,by omega⟩

theorem cap_entry (lt : i<n) : starts (cap C n) x i ↔ starts C x i := by
  simp only [starts,cap,ite_eq_left lt]
  constructor
  · rintro ⟨p,q⟩
    exact ⟨p,fun j h => by simpa only [ite_eq_left (h.trans lt)] using (q j h)⟩
  rintro ⟨p,q⟩
  exact ⟨p,fun j h => by simpa only [ite_eq_left (h.trans lt)] using (q j h)⟩

theorem front_cap (n : ℕ) (C : ℕ → Set Tape) :
    front (n+1) (cap C n) = (front n C)ᶜ := by
  ext x
  constructor
  · rintro ⟨i,hi,si,pi⟩ ⟨j,hj,sj,pj⟩
    have := starts_unique si ((cap_entry hj).mpr sj)
    omega
  intro no
  obtain ⟨i,s⟩ := start_exists (C:=cap C n) (x:=x) ⟨n,by simp [cap]⟩
  have hi : i ≤ n := Nat.le_of_not_gt fun h => s.2 n h (by simp [cap])
  refine ⟨i,by omega,s,?_⟩
  by_contra opposite
  have l : i<n := by omega
  exact no ⟨i,l,(cap_entry l).mp s,by omega⟩

theorem successor (h : D n A) : D (n+1) A ∧ D (n+1) Aᶜ := by
  obtain ⟨C,hm,hf,rfl⟩ := h
  exact ⟨⟨lag C,lag_mono hm,lag_F hf,(front_lag n C).symm⟩,
    ⟨cap C n,cap_mono hm n,cap_F hf n,(front_cap n C).symm⟩⟩

theorem level_nondual (n : ℕ) : ∃ A : Set Tape, D n A ∧ ¬ D n Aᶜ :=
  ⟨_,front_positive n,front_nondual n⟩

/-- Both polarities of level n embed in level n+1. A single set there
escapes both lower polarities, with no exception at n=0. -/
theorem strict_successor (n : ℕ) :
    (∀ A, D n A → D (n+1) A ∧ D (n+1) Aᶜ) ∧
    ∃ B, D (n+1) B ∧ ¬ D n B ∧ ¬ D n Bᶜ := by
  obtain ⟨B,h,hd⟩ := level_nondual (n+1)
  exact ⟨fun _ p => successor p,B,h,fun p => hd (successor p).2,fun p => hd (successor p).1⟩

theorem finite_ambiguous (h : D n A) : Ambiguous A := by
  obtain ⟨C,_,hf,rfl⟩ := h
  rw [finite_formula]
  let P := fun s : Finset (Fin n) => ∃ i : Fin n, i.val%2 ≠ n%2 ∧ i ∈ s ∧
    ∀ j < i, j ∉ s
  have t := boolean_ambiguous P (fun i : Fin n => C i.val) (fun _ => hf _)
  have e : finiteDifference (fun i : Fin n => C i.val) =
      {x | P (yes (fun i : Fin n => C i.val) x)} := by
    ext x
    simp only [finiteDifference,P,mem_yes,Set.mem_ofPred_eq]
  rw [e]
  exact t

/-- The order-equality set with nonbases excluded escapes the entire
finite hierarchy and its dual, not merely each one in isolation. -/
theorem strict_limit :
    DifferenceOmega equalOrder ∧ ¬ DifferenceOmega equalOrderᶜ ∧
    ∀ n : ℕ, ¬ D n equalOrder ∧ ¬ D n equalOrderᶜ :=
  ⟨sharp_global.1,sharp_global.2,fun _ =>
    ⟨fun h => sharp_global.2 (finite_ambiguous h).2,
     fun h => sharp_global.2 (finite_ambiguous h).1⟩⟩

end Erdos338.Rank.Diagonal
end
