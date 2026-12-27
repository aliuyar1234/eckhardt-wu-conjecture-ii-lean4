module

public import EW.BasisChange
public import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW.Fourier
noncomputable section
open Real Complex
variable {k : ℕ}

def root (k : ℕ) := Complex.exp (2 * π * I / k)
def freq (j : Fin k) := root k ^ j.val
def coeff (i j : Fin k) := amp k * (freq j)^i.val

lemma freq_exp (j : Fin k) : freq j = cis (2 * π * j.val / k) := by
  rw [freq,root,cis,← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

lemma freq_unit (j : Fin k) : freq j ∈ unitary ℂ := by rw [freq_exp]; exact phase_unit (cis_norm _)

lemma root_prim (hk : 0 < k) : IsPrimitiveRoot (root k) k := Complex.isPrimitiveRoot_exp k hk.ne'

lemma freq_pow (j : Fin k) : freq j ^ k = 1 := by
  rw [freq,← pow_mul,pow_mul',(root_prim (Nat.zero_lt_of_lt j.isLt)).pow_eq_one,one_pow]

lemma freq_zero (k : ℕ) : freq (0:Fin (k+1)) = 1 := by simp [freq]

lemma freq_inj : Function.Injective (freq (k := k)) :=
  fun i j he => Fin.ext ((root_prim (Nat.zero_lt_of_lt j.isLt)).pow_inj i.isLt j.isLt he)

lemma ratio_ne {i j : Fin k} (h : i ≠ j) : star (freq i) * freq j ≠ 1 := by
  intro he
  have hh := congrArg (freq i * ·) he
  rw [← mul_assoc,Unitary.mul_star_self_of_mem (freq_unit i),one_mul,mul_one] at hh
  exact h (freq_inj hh.symm)

lemma freq_sum {i j : Fin k} (h : i ≠ j) :
    ∑ a : Fin k, (star (freq i)*freq j)^a.val = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun n => (star (freq i)*freq j)^n),geom_sum_eq (ratio_ne h),
    mul_pow,← star_pow,freq_pow,freq_pow,star_one,one_mul,sub_self,zero_div]

lemma coeff_symm (i j : Fin k) : coeff i j = coeff j i := by
  rw [coeff,coeff,freq,freq,← pow_mul,← pow_mul,Nat.mul_comm i.val]

lemma basis (k : ℕ) : BasisChange (coeff (k := k)) := by
  refine ⟨coeff_symm,fun i j => ?_⟩
  have he (a : Fin k) : star (coeff a i) * coeff a j =
      (amp k * amp k) * (star (freq i) * freq j)^a.val := by
    rw [coeff,coeff,star_mul,amp_star,star_pow,mul_pow]
    ring
  simp only [he,← Finset.mul_sum]
  split
  · rename_i h; subst j
    rw [Unitary.star_mul_self_of_mem (freq_unit i)]
    simp only [one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    exact amp_scale (Nat.zero_lt_of_lt i.isLt)
  · rw [freq_sum ‹_›,mul_zero]

lemma coeff_next (i j : Fin k) : coeff (finRotate k i) j = coeff i j * freq j := by
  rw [coeff,coeff,mul_assoc,← pow_succ]
  rcases rotate_cases i with h|⟨h,hh⟩
  · rw [h]
  · rw [h,hh,pow_zero,freq_pow]

lemma freq_near (j : Fin k) : ‖freq j.succ - freq j‖ ≤ 2*(π/k) := by
  have hk : (0:ℝ) < k := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt)
  have hj : (j.val:ℝ) < k := by exact_mod_cast j.isLt
  have hj' : 0 ≤ (j.val:ℝ) := Nat.cast_nonneg _
  rw [freq_exp,freq_exp]
  apply (cis_lip _ _).trans
  rw [Fin.val_succ,Nat.cast_succ,Nat.cast_succ]
  have h : 0 ≤ 2*π*((j.val:ℝ)+1)/(k+1) - 2*π*j.val/k := by
    field_simp
    nlinarith [mul_pos Real.pi_pos (sub_pos.mpr hj)]
  rw [abs_of_nonneg h]
  field_simp
  nlinarith [Real.pi_pos,mul_nonneg Real.pi_pos.le hj']

end
end EW.Fourier
