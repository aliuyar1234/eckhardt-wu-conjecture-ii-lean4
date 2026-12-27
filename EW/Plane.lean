module

public import EW.Ladder

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section
open Real

variable {A : Type*} [CStarAlgebra A] {p q v : A}

structure Plane (p q v : A) : Prop where
  col : Initial p v
  fin : v*star v=q
  ortho : p*q = 0

def skew (v : A) := v - star v

def changeBy (p q v : A) (t : ℝ) := (cos t - 1) • (p+q) + sin t • skew v

lemma skew_star (v : A) : star (skew v) = -skew v := by
  rw [skew,star_sub,star_star,neg_sub]

lemma change_zero (p q v : A) : changeBy p q v 0 = 0 := by simp [changeBy]

lemma change_star (p q v : A) (hp : IsStarProjection (p+q)) (t : ℝ) :
    star (changeBy p q v t) = changeBy p q v (-t) := by
  rw [changeBy,changeBy,star_add,star_smul,star_smul,star_trivial (cos t-1),star_trivial (sin t),hp.star_eq,
    skew_star,smul_neg,cos_neg,sin_neg,neg_smul]

lemma change_map (β : Aut A) (p q v : A) (t : ℝ) :
    β (changeBy p q v t) = changeBy (β p) (β q) (β v) t := by
  simp only [changeBy,skew,← Complex.coe_smul,map_add,map_smul,map_sub,map_star]

namespace Plane
variable (h : Plane p q v)
include h

lemma first : IsStarProjection p := h.col.proj
lemma second : IsStarProjection q := h.fin ▸ h.col.fin
lemma support : IsStarProjection (p+q) := h.first.add h.second h.ortho
lemma rev : q*p=0 := h.first.orth_rev h.second h.ortho
lemma qv : q*v=v := by rw [← h.fin,h.col.range_eq]
lemma vq : v*q=0 := by
  conv_lhs => lhs; rw [← h.col.right]
  rw [mul_assoc,h.ortho,mul_zero]
lemma pv : p*v=0 := by
  conv_lhs => rhs; rw [← h.qv]
  rw [← mul_assoc,h.ortho,zero_mul]

lemma vp' : star v * p = 0 := by
  simpa only [star_mul,h.first.star_eq,star_zero] using congrArg star h.pv
lemma vq' : star v * q = star v := by
  simpa only [star_mul,h.second.star_eq] using congrArg star h.qv
lemma qv' : q * star v = 0 := by
  simpa only [star_mul,h.second.star_eq,star_zero] using congrArg star h.vq

lemma left : (p+q)*skew v = skew v := by
  rw [skew,mul_sub,add_mul,add_mul,h.pv,h.qv,h.col.left,h.qv',zero_add,add_zero]
lemma right : skew v*(p+q) = skew v := by
  rw [skew,sub_mul,mul_add,mul_add,h.col.right,h.vq,h.vp',h.vq',zero_add,add_zero]
lemma skew_sq : skew v * skew v = -(p+q) := by
  have hh : v*v = 0 := zero_mul_meet h.ortho h.col.right h.qv
  have hh' : star v * star v = 0 := by rw [← star_mul,hh,star_zero]
  rw [skew,sub_mul,mul_sub,mul_sub,hh,hh',h.col.init,h.fin]
  abel

lemma skew_norm : ‖skew v‖ ≤ 1 := by
  have hh : ‖skew v‖ * ‖skew v‖ ≤ 1 := by
    rw [← CStarRing.norm_star_mul_self,skew_star,neg_mul,h.skew_sq,neg_neg]
    exact h.support.norm_le
  nlinarith [norm_nonneg (skew v)]

lemma left_change (t : ℝ) : (p+q)*changeBy p q v t = changeBy p q v t := by
  rw [changeBy,mul_add,mul_smul_comm,mul_smul_comm,h.support.idem,h.left]

lemma right_change (t : ℝ) : changeBy p q v t*(p+q) = changeBy p q v t := by
  rw [changeBy,add_mul,smul_mul_assoc,smul_mul_assoc,h.support.idem,h.right]

lemma change_lip (a b : ℝ) : ‖changeBy p q v a - changeBy p q v b‖ ≤ 2*|a-b| := by
  have he : changeBy p q v a - changeBy p q v b =
      (cos a-cos b) • (p+q) + (sin a-sin b) • skew v := by
    rw [changeBy,changeBy,add_sub_add_comm,← sub_smul,← sub_smul,sub_sub_sub_cancel_right]
  rw [he,two_mul]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) h.support.norm_le).trans
    (abs_cos_sub_cos_le _ _)) ((mul_le_of_le_one_right (abs_nonneg _) h.skew_norm).trans
    (abs_sin_sub_sin_le _ _))

end Plane
end
end EW
