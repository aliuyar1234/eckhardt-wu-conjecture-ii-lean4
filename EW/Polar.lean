module

public import EW.LocalModel
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section

variable {N : Type} [Group N] {A : Type*} [CStarAlgebra A]

lemma inv_in {D : StarSubalgebra ℂ A} [FiniteDimensional ℂ D] {x : A}
    (hx : x ∈ D) (hu : IsUnit x) : Ring.inverse x ∈ D := by
  let L := LinearMap.mulLeft ℂ (⟨x,hx⟩ : D)
  have hi : Function.Injective L := fun _ _ he => Subtype.ext (hu.mul_left_cancel (congrArg Subtype.val he))
  obtain ⟨b,hb⟩ := LinearMap.injective_iff_surjective.mp hi 1
  have hh : x*b.val = 1 := congrArg Subtype.val hb
  have h : b.val = Ring.inverse x := hu.mul_left_cancel (hh.trans (Ring.mul_inverse_cancel _ hu).symm)
  exact h ▸ b.property

variable [PartialOrder A] [StarOrderedRing A]

lemma sqrt_in {D : StarSubalgebra ℂ A} [IsClosed (D : Set A)] {x : A} (hx : x ∈ D) :
    CFC.sqrt x ∈ D := by
  rw [CFC.sqrt_eq_cfc]
  exact cfc_nnreal_mem (𝕜 := ℂ) _ hx

def polar (x : A) : A := x * Ring.inverse (CFC.abs x)

lemma polar_in {D : StarSubalgebra ℂ A} [FiniteDimensional ℂ D] [IsClosed (D : Set A)]
    {x : A} (hx : x ∈ D) (hu : IsUnit x) : polar x ∈ D := by
  have hi : CFC.sqrt (star x * x) ∈ D := sqrt_in (D := D) (D.mul_mem (D.star_mem' hx) hx)
  have hh : IsUnit (CFC.abs x) := (CFC.isUnit_sqrt_iff (star x*x)).mpr (hu.star.mul hu)
  exact D.mul_mem hx (inv_in (D := D) hi hh)

lemma polar_unit {x : A} (hu : IsUnit x) : polar x ∈ unitary A := by
  let r := CFC.abs x
  have hr : IsUnit r := (CFC.isUnit_sqrt_iff (star x*x)).mpr (hu.star.mul hu)
  have hs : star r = r := (CFC.abs_nonneg _).star_eq
  have hp : polar x * r = x := by rw [polar,mul_assoc,Ring.inverse_mul_cancel _ hr,mul_one]
  have hi : IsUnit (polar x) := hu.mul
    (isUnit_iff_exists.mpr ⟨r,Ring.inverse_mul_cancel _ hr,Ring.mul_inverse_cancel _ hr⟩)
  have hl : star (polar x) * polar x = 1 := by
    apply hr.star.mul_left_cancel
    apply hr.mul_right_cancel
    rw [mul_one,← mul_assoc,← star_mul,mul_assoc, hp,hs]
    exact (CFC.abs_mul_abs x).symm
  exact ⟨hl,hi.mul_right_cancel (by rw [mul_assoc,hl,mul_one,one_mul])⟩

lemma polar_move {d x y : A} (hu : IsUnit d) (hd : d*x = y*d) (hs : star d * y = x * star d) :
    polar d * x = y * polar d := by
  have hc : Commute (star d*d) x := by rw [commute_iff_eq,mul_assoc,hd,← mul_assoc,hs,mul_assoc]
  have hr : Commute (CFC.abs d) x := by
    change Commute (CFC.sqrt (star d*d)) x
    rw [CFC.sqrt_eq_cfc]
    exact hc.cfc_nnreal _
  have hi : IsUnit (CFC.abs d) := (CFC.isUnit_sqrt_iff (star d*d)).mpr (hu.star.mul hu)
  have he : polar d * CFC.abs d = d := by
    rw [polar,mul_assoc,Ring.inverse_mul_cancel _ hi,mul_one]
  apply hi.mul_right_cancel
  rw [mul_assoc,← hr.eq,← mul_assoc,he,mul_assoc,he,hd]

lemma polar_delta (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : A, ‖x - 1‖ < δ → IsUnit x ∧ ‖polar x - 1‖ < ε := by
  obtain ⟨r,hr,h⟩ := Metric.continuousAt_iff.mp
    (CFC.continuous_abs.continuousAt (x := (1:A))) (ε/2) (by linarith)
  refine ⟨min r (min 1 (ε/2)),by positivity,fun x hx => ?_⟩
  obtain ⟨h1,h2,h3⟩ := (show ‖x-1‖ < r ∧ ‖x-1‖ < 1 ∧ ‖x-1‖ < ε/2 by simpa only [lt_min_iff] using hx)
  have hu : IsUnit x := ⟨Units.oneSub (1-x) (by rwa [norm_sub_rev]),by simp⟩
  have h4 : ‖CFC.abs x - 1‖ < ε/2 := by
    have := h (show dist x 1 < r by rwa [dist_eq_norm])
    rwa [CFC.abs_one,dist_eq_norm] at this
  have hi : IsUnit (CFC.abs x) := (CFC.isUnit_sqrt_iff (star x*x)).mpr (hu.star.mul hu)
  have hh : ‖polar x - x‖ < ε/2 := by
    have hei : polar x - x = polar x * (1 - CFC.abs x) := by
      rw [mul_sub,mul_one,polar,mul_assoc,Ring.inverse_mul_cancel _ hi,mul_one]
    rw [hei]
    apply lt_of_le_of_lt ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
      (norm_unit_le (polar_unit hu))))
    rwa [norm_sub_rev]
  exact ⟨hu,lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _ x _) (by linarith)⟩

end
end EW
