import BinaryForm
import Mathlib.NumberTheory.SumFourSquares

namespace Erdos338.Binary
set_option autoImplicit false

/- A cross pair transforms to two coordinates of weight five.
   Each new coordinate has the parity of the old one in the same block. -/
theorem five_pair {u v : ℤ} (h : 5 ∣ u^2+v^2) :
    ∃ r s : ℤ, u^2+v^2 = 5*(r^2+s^2) ∧ r%2=u%2 ∧ s%2=v%2 := by
  have aux (w : ℤ) (hw : 5 ∣ u+2*w) :
      ∃ r s : ℤ, u^2+w^2 = 5*(r^2+s^2) ∧ r%2=u%2 ∧ s%2=w%2 := by
    obtain ⟨r, hr⟩ := hw
    obtain ⟨s, hs⟩ : 5 ∣ 2*u-w := by omega
    refine ⟨r,s,?_,by omega,by omega⟩
    rw [show u = r+2*s by omega, show w = 2*r-s by omega]
    ring
  have hp : Prime (5 : ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 5)
  have he : 5 ∣ (u+2*v)*(u-2*v) := by
    rw [show (u+2*v)*(u-2*v) = u^2+v^2-5*v^2 by ring]
    exact dvd_sub h (dvd_mul_right _ _)
  rcases hp.dvd_or_dvd he with h₁|h₂
  · exact aux v h₁
  · obtain ⟨r,s,e,p,q⟩ := aux (-v) (by omega)
    rw [neg_sq] at e
    exact ⟨r,s,e,p,by omega⟩


theorem two_pair {a b : ℤ} (par : a%2=b%2) : ∃ z w : ℤ, a^2+b^2=2*(z^2+w^2) := by
  obtain ⟨z,hz⟩ : 2 ∣ a+b := by omega
  obtain ⟨w,hw⟩ : 2 ∣ a-b := by omega
  exact ⟨z,w,by rw [show a = z+w by omega, show b = z-w by omega]; ring⟩

theorem ten_pair {a b : ℤ} (h : 5 ∣ a^2+b^2) (par : a%2=b%2) :
    ∃ z w : ℤ, a^2+b^2=10*(z^2+w^2) := by
  obtain ⟨u,v,e,hu,hv⟩ := five_pair h
  obtain ⟨z,w,eq⟩ := two_pair (a := u) (b := v) (by omega)
  exact ⟨z,w,by rw [e,eq]; ring⟩

end Erdos338.Binary
