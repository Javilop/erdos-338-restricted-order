import BinaryRep
import BinaryEscape
import BinaryReflect

/-! The two forms of discriminant -20, after reflection and diagonal escape. -/
namespace Erdos338.Binary
open Five
set_option autoImplicit false

theorem five_f_except (n : ℕ) (h : n ≠ 3) : RepresentsTwo 1 0 5 n :=
  f_of_obstruction n h obstruct_f

theorem five_g_except (n : ℕ) (h : n ≠ 1) : RepresentsTwo 2 2 3 n :=
  g_of_obstruction five_f_except n h obstruct_g

theorem five_f (n : ℕ) (h : 4 ≤ n) : RepresentsTwo 1 0 5 n :=
  five_f_except n (by omega)

theorem five_g (n : ℕ) (h : 4 ≤ n) : RepresentsTwo 2 2 3 n :=
  five_g_except n (by omega)

end Erdos338.Binary
