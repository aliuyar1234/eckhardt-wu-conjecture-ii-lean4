module

public import EW.Gram

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section
open scoped CStarAlgebra ComplexOrder

variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

omit [PartialOrder A] [StarOrderedRing A] in
lemma norm_unit_le {x : A} (h : x ∈ unitary A) : ‖x‖ ≤ 1 := by
  rcases subsingleton_or_nontrivial A with hA|hA
  · rw [Subsingleton.elim x 0,norm_zero]; exact zero_le_one
  · exact (CStarRing.norm_of_mem_unitary h).le

omit [PartialOrder A] [StarOrderedRing A] in
lemma square_expand {ι : Type*} [Fintype ι] (a b : ι → A) :
    (∑ i, ∑ j, star (b i) * (star (a i)*a j) * b j) =
    star (∑ i, a i*b i) * (∑ i, a i*b i) := by
  rw [star_sum,Finset.sum_mul]
  simp only [Finset.mul_sum,star_mul,mul_assoc]

namespace Gram
variable {f : A →ₗ[ℂ] B} (h : Gram f)
include h

lemma matrix_row {n : ℕ} (a : Fin n → A) :
    0 ≤ CStarMatrix.ofMatrix (fun i j => f (star (a i) * a j) : Matrix (Fin n) (Fin n) B) := by
  apply matrix_pos
  · apply CStarMatrix.ext
    intro i j
    rw [CStarMatrix.star_apply]
    change star (f (star (a j)*a i)) = f (star (a i)*a j)
    rw [← h.star_eq,star_mul,star_star]
  · exact h n a

lemma comp {C : Type*} [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C] {g : B →ₗ[ℂ] C}
    (hg : Gram g) : Gram (g.comp f) := by
  intro n a b
  obtain ⟨c,hc⟩ := pos_square (h.matrix_row a)
  have he (i j : Fin n) : f (star (a i) * a j) = ∑ k, star (c k i) * c k j := by
    have hh := congrArg (fun M => M i j) hc
    rw [CStarMatrix.mul_apply] at hh
    simp only [CStarMatrix.star_apply] at hh
    exact hh
  simp only [LinearMap.comp_apply,he,map_sum,Finset.mul_sum,Finset.sum_mul]
  conv_rhs =>
    enter [2,i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_nonneg (fun k _ => hg n (fun i => c k i) b)

lemma schwarz (hu : f 1 = 1) (x : A) :
    star (f x) * f x ≤ f (star x * x) := by
  have hh := h 2 ![x,1] ![1,-f x]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, star_one, one_mul,
    mul_one, star_neg, hu, h.star_eq] at hh
  apply sub_nonneg.mp
  convert hh using 1
  noncomm_ring

lemma norm_le (hu : f 1 = 1) (x : A) : ‖f x‖ ≤ ‖x‖ := by
  have h1 : ‖f (star x * x)‖ ≤ ‖f 1‖ * ‖star x * x‖ :=
    (PositiveLinearMap.ofClass h.cp).norm_apply_le_of_nonneg _ (star_mul_self_nonneg x)
  have h2 := CStarAlgebra.norm_le_norm_of_le_of_nonneg (h.schwarz hu x)
    (star_mul_self_nonneg _)
  have h3 := h2.trans (h1.trans (mul_le_of_le_one_left (norm_nonneg _)
    (by rw [hu]; exact norm_unit_le (unitary B).one_mem)))
  rw [CStarRing.norm_star_mul_self,CStarRing.norm_star_mul_self] at h3
  nlinarith [norm_nonneg x,norm_nonneg (f x)]

lemma defect (hu : f 1 = 1) {x : A} (hx : x ∈ unitary A) (y : A) :
    ‖f (x*y) - f x * f y‖ * ‖f (x*y) - f x * f y‖ ≤
      ‖f (star y*y) - star (f y)*f y‖ := by
  let d := f (x*y) - f x * f y
  have hh := h 3 ![y,star x,1] ![1,-d,-f y]
  have hx' : x * star x = 1 := hx.2
  have he : f (star y * star x) = star (f (x*y)) := by rw [← star_mul, h.star_eq]
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
    star_one, one_mul, mul_one, star_neg, star_star, hx', he, hu, h.star_eq] at hh
  have hb : star d * d ≤ f (star y * y) - star (f y) * f y := by
    apply sub_nonneg.mp
    convert hh using 1
    dsimp only [d]
    simp only [star_sub,star_mul]
    noncomm_ring
  rw [← CStarRing.norm_star_mul_self]
  exact CStarAlgebra.norm_le_norm_of_le_of_nonneg hb (star_mul_self_nonneg _)

end Gram
end
end EW
