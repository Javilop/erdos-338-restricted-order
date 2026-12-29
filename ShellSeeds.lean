import ShellGraph

/-!
The input to the graph argument uses only a bounded prefix and two
membership probes per index. No hypothesis about the representation
function or the exceptional set is used.
-/
set_option autoImplicit false
namespace Erdos338.Four.Shell
open Finset
open scoped Classical
noncomputable section

variable {A : Set ℕ} {h q d L M k : ℕ} {x : ℕ → ℕ}

/-- A fixed finite interval generated inside the prefix [0,L). -/
def Prefix (A : Set ℕ) (h q d L : ℕ) : Prop :=
  ∀ r < 2*q, ∃ S : Finset ℕ, (∀ a ∈ S, a ∈ A ∧ a < L) ∧ S.card < h ∧
    ∑ a ∈ S, a = d + r

def startAt (q d L : ℕ) := L + d + 2*q

/-- Two consecutive holes on one progression, tested by individual
membership in A. The step q can be any positive integer. -/
def marked (A : Set ℕ) (q d L n : ℕ) : Prop :=
  startAt q d L ≤ n ∧ n - (n%q) - d ∉ A ∧ n - (n%q) - d - q ∉ A

structure Data (A : Set ℕ) (h q d L M k : ℕ) : Prop where
  pos : 0 < q
  init : Prefix A h q d L
  room : 2*startAt q d L ≤ M
  location : ∀ n, marked A q d L n → M ≤ n ∧ n ≤ 2*M
  growth : Sparse (marked A q d L) M k

private theorem Prefix.attach (p : Prefix A h q d L) {r b n : ℕ}
    (hr : r < 2*q) (hb : b ∈ A) (hl : L ≤ b) (e : b + (d+r) = n) :
    n ∈ resSumset A h := by
  obtain ⟨S,sub,sz,s⟩ := p r hr
  have nb : b ∉ S := fun he => (not_lt.mpr hl) (sub b he).2
  refine ⟨insert b S,?_,?_,?_⟩
  · intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact hb
    · exact (sub a ha).1
  · rw [card_insert_of_notMem nb]
    exact sz
  · rw [sum_insert nb,s,e]

theorem Data.band (a : Data A h q d L M k) :
    Band A h (startAt q d L) M k (marked A q d L) := by
  refine ⟨a.room,fun n _ => a.location n,?_,a.growth⟩
  intro n hn success
  have small := Nat.mod_lt n a.pos
  have big := hn
  unfold startAt at big
  by_cases first : n - n%q - d ∈ A
  · exact a.init.attach (r:=n%q) (by omega) first (by omega) (by omega)
  have second : n - n%q - d - q ∈ A := by
    by_contra fail
    exact success ⟨hn,first,fail⟩
  exact a.init.attach (r:=n%q + q) (by omega) second (by omega) (by omega)

theorem Data.clique (a : Data A h q d L M k) (inc : StrictMono x) :
    tetrahedron A h x (budget (startAt q d L) k) :=
  a.band.clique inc

theorem Data.passes (a : Data A h q d L M k) : test A h :=
  a.band.passes

/-- The order corollary passes through the graph criterion. -/
theorem Data.orders (a : Data A h q d L M k) (ho : HasOrder A h)
    (least : ∀ t, HasOrder A t → h ≤ t) :
    restrictedOrder A = basisOrder A :=
  (Four.eq_order A ⟨h,ho⟩).mpr ⟨h,ho,least,a.passes⟩

end
end Erdos338.Four.Shell
