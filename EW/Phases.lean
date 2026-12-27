module

public import EW.Patch
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Spectrum

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section

variable {N : Type} [Group N] {A : Type*} [CStarAlgebra A]

open Complex Real

lemma power_spectrum {x : A} {m : ℕ} (hm : 0 < m) (he : x^m = 1) :
    (spectrum ℂ x).Finite := by
  apply (Polynomial.nthRootsFinset m (1:ℂ)).finite_toSet.subset
  intro z hz
  have hh := spectrum.pow_mem_pow x m hz
  rw [he,spectrum.mem_iff] at hh
  apply (Polynomial.mem_nthRootsFinset hm _).mpr
  by_contra h
  have hu := (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr h)).map (algebraMap ℂ A)
  rw [map_sub,map_one] at hu
  exact hh hu

def cis (a : ℝ) : ℂ := Complex.exp (a * Complex.I)
lemma cis_norm (a : ℝ) : ‖cis a‖ = 1 := Complex.norm_exp_ofReal_mul_I _
lemma cis_add (a b : ℝ) : cis (a+b) = cis a * cis b := by
  rw [cis,cis,cis,ofReal_add,add_mul,Complex.exp_add]
lemma cis_zero : cis 0 = 1 := by simp [cis]
lemma cis_lip (a b : ℝ) : ‖cis a - cis b‖ ≤ |a-b| := by
  have he : cis a - cis b = (cis (a-b)-1) * cis b := by
    rw [sub_mul,one_mul,← cis_add,sub_add_cancel]
  rw [he,norm_mul,cis_norm,mul_one,cis,mul_comm _ I,← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

def frac (m i : ℕ) (z : ℂ) := cis (z.arg * i / m)
def walk (x : A) (m i : ℕ) : A := cfc (frac m i) x

lemma walk_unit {x : A} (hu : x ∈ unitary A) (hf : (spectrum ℂ x).Finite) (m i : ℕ) :
    walk x m i ∈ unitary A :=
  (cfc_unitary_iff _ _ (isStarNormal_of_mem_unitary hu) (hf.continuousOn _)).mpr fun _ _ =>
    (phase_unit (cis_norm _)).1

lemma walk_mem {D : StarSubalgebra ℂ A} [IsClosed (D : Set A)] {x : A} (hx : x ∈ D)
    (m i : ℕ) : walk x m i ∈ D := cfc_mem (𝕜' := ℂ) _ hx

lemma walk_commute {x y : A} (hu : x ∈ unitary A) (h : Commute x y) (m i : ℕ) :
    Commute (walk x m i) y := by
  have hs : Commute (star x) y := by
    rw [commute_iff_eq]
    calc
      star x * y = star x * (y * (x * star x)) := by rw [Unitary.mul_star_self_of_mem hu,mul_one]
      _ = y * star x := by rw [← mul_assoc y,← h.eq,← mul_assoc,← mul_assoc,
        Unitary.star_mul_self_of_mem hu,one_mul]
  exact h.cfc hs _

lemma walk_start {x : A} (hu : x ∈ unitary A) (m : ℕ) : walk x m 0 = 1 := by
  have he : frac m 0 = fun _ => 1 := by funext z; simp [frac,cis_zero]
  rw [walk,he,cfc_const_one _ _ (isStarNormal_of_mem_unitary hu)]

lemma walk_end {x : A} (hu : x ∈ unitary A) {m : ℕ} (hm : 0 < m) :
    walk x m m = x := by
  have he : Set.EqOn (frac m m) id (spectrum ℂ x) := by
    intro z hz
    have hh := norm_mul_exp_arg_mul_I z
    rw [spectrum.norm_eq_one_of_unitary hu hz,ofReal_one,one_mul] at hh
    rw [frac,mul_div_cancel_right₀ _ (by positivity : (m:ℝ) ≠ 0)]
    exact hh
  rw [walk,cfc_congr he,cfc_id _ _ (isStarNormal_of_mem_unitary hu)]

lemma walk_step {x : A} (hf : (spectrum ℂ x).Finite) {m : ℕ} (hm : 0 < m) (i : ℕ) :
    ‖walk x m (i+1) - walk x m i‖ ≤ π / m := by
  rw [walk,walk,← cfc_sub _ _ _ (hf.continuousOn _) (hf.continuousOn _)]
  apply norm_cfc_le (by positivity)
  intro z _
  apply (cis_lip _ _).trans
  rw [Nat.cast_succ,← sub_div,show z.arg * ((i:ℝ)+1) - z.arg*i = z.arg by ring,abs_div,
    abs_of_pos (by positivity : (0:ℝ)<m)]
  exact div_le_div_of_nonneg_right (Complex.abs_arg_le_pi z) (by positivity)

lemma ad_dist {v w x : A} (hv : v ∈ unitary A) (hw : w ∈ unitary A) (hx : ‖x‖ ≤ 1) :
    ‖Ad hv x - Ad hw x‖ ≤ 2 * ‖v-w‖ := by
  have he : Ad hv x - Ad hw x = (v-w)*x*star v + w*x*star (v-w) := by
    rw [ad_apply,ad_apply,star_sub]; noncomm_ring
  rw [he,two_mul]
  apply (norm_add_le _ _).trans
  exact add_le_add ((norm_right_le _ (norm_unit_le (Unitary.star_mem hv))).trans
    (norm_right_le _ hx)) ((norm_left_le ((norm_left_le (norm_unit_le hw) x).trans hx) _).trans_eq
      (norm_star _))

end
end EW
