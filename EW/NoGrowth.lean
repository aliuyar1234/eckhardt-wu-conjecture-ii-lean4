module

public import EW.Group
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
open scoped Pointwise

lemma square_le_two_pow {m : ℕ} (hm : 4 ≤ m) : m*m ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul_right k hk]

lemma exponential_gt_polynomial (C d : ℕ) :
    ∃ n : ℕ, C * (n+1)^d < 2^n := by
  let m := C+d+4
  have hm : 4 ≤ m := by dsimp [m]; omega
  have h : C+(m+1)*d < m*m := by dsimp [m]; nlinarith
  refine ⟨2^m,?_⟩
  have hstep : 2^m + 1 ≤ 2^(m+1) := by
    have := Nat.one_le_pow m 2 (by decide)
    rw [pow_succ 2 m]
    omega
  calc
    C * (2^m+1)^d ≤ 2^C * (2^(m+1))^d :=
      Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hstep _)
    _ = 2^(C+(m+1)*d) := by rw [pow_add 2 C,pow_mul]
    _ < 2^(2^m) := Nat.pow_lt_pow_right (by decide) (h.trans_le (square_le_two_pow hm))

theorem Stage.no_polynomial (C d : ℕ) :
    ∃ n : ℕ, C * (n+1)^d < (Stage.S ^ n).ncard := by
  obtain ⟨n,h⟩ := exponential_gt_polynomial C d
  exact ⟨n,h.trans_le (Stage.growth _)⟩

end EW
