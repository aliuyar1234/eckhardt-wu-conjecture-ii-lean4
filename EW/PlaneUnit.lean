module

public import EW.Plane

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section
open Real

variable {A : Type*} [CStarAlgebra A] {p q v : A}

lemma change_mem {D : StarSubalgebra ℂ A} (hp : p ∈ D) (hq : q ∈ D) (hv : v ∈ D) (t : ℝ) :
    changeBy p q v t ∈ D := by
  rw [changeBy,← Complex.coe_smul,← Complex.coe_smul (sin t)]
  exact D.add_mem (D.smul_mem (D.add_mem hp hq) _)
    (D.smul_mem (D.sub_mem hv (D.star_mem' hv)) _)

lemma change_comm {x : A} (hp : Commute p x) (hq : Commute q x)
    (hv : Commute v x) (hs : Commute v (star x)) (t : ℝ) : Commute (changeBy p q v t) x :=
  ((hp.add_left hq).smul_left _).add_left ((hv.sub_left hs.star_left).smul_left _)

namespace Plane
variable (h : Plane p q v)
include h

lemma rotation_cancel (t : ℝ) :
    (1+changeBy p q v (-t)) * (1+changeBy p q v t) = 1 := by
  have he (a b : ℝ) (ha : a^2+b^2=1) :
      (1+((a-1) • (p+q)+(-b) • skew v)) * (1+((a-1) • (p+q)+b • skew v)) = 1 := by
    let x := (a-1) • (p+q)
    let y := b • skew v
    have hc : x*y = y*x := by
      unfold x y
      rw [smul_mul_assoc,mul_smul_comm,h.left,mul_smul_comm,smul_mul_assoc,h.right]
    have hx : x*x = ((a-1)*(a-1)) • (p+q) := by
      rw [show x = _ from rfl,smul_mul_assoc,mul_smul_comm,h.support.idem,smul_smul]
    have hy : y*y = -(b*b) • (p+q) := by
      unfold y
      rw [smul_mul_assoc,mul_smul_comm,h.skew_sq,smul_smul,neg_smul,smul_neg]
    rw [neg_smul]
    change (1+(x + -y)) * (1+(x+y)) = 1
    have he : x+x+x*x-y*y = 0 := by
      rw [hx,hy]
      unfold x
      rw [← add_smul,← add_smul,← sub_smul,
        show a-1+(a-1)+(a-1)*(a-1)- -(b*b) = 0 by nlinarith,zero_smul]
    calc
      _ = 1 + (x+x+x*x-y*y) + (x*y-y*x) := by noncomm_ring
      _ = _ := by rw [he,hc,sub_self,add_zero,add_zero]
  rw [changeBy,changeBy,cos_neg,sin_neg]
  exact he _ _ (Real.cos_sq_add_sin_sq _)

lemma rotation_unit (t : ℝ) : 1+changeBy p q v t ∈ unitary A := by
  constructor
  · rw [star_add,star_one,change_star _ _ _ h.support,h.rotation_cancel]
  · rw [star_add,star_one,change_star _ _ _ h.support]
    simpa only [neg_neg] using h.rotation_cancel (-t)

lemma exchange : (1+changeBy p q v (π/2)) * q = p*(1+changeBy p q v (π/2)) := by
  rw [changeBy,cos_pi_div_two,sin_pi_div_two,zero_sub,neg_smul,one_smul,one_smul,skew,
    add_mul,one_mul,add_mul,neg_mul,add_mul,h.ortho,h.second.idem,sub_mul,h.vq,h.vq',
    mul_add,mul_one,mul_add,mul_neg,mul_add,h.first.idem,h.ortho,mul_sub,h.pv,h.col.left]
  abel

lemma change_zero_left {x : A} (ha : (p+q)*x=0) (t : ℝ) : changeBy p q v t * x = 0 := by
  calc
    _ = changeBy p q v t * (p+q) * x := by rw [h.right_change]
    _ = 0 := by rw [mul_assoc,ha,mul_zero]

lemma change_zero_right {x : A} (ha : x*(p+q)=0) (t : ℝ) : x * changeBy p q v t = 0 := by
  calc
    _ = x * ((p+q) * changeBy p q v t) := by rw [h.left_change]
    _ = 0 := by rw [← mul_assoc,ha,zero_mul]

end Plane
end
end EW
