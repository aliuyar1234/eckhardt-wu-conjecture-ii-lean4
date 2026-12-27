module

public import EW.Drift

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section

variable {N : Type} [Group N] {A : Type*} [CStarAlgebra A]

open Real Finset
namespace Sweep
variable {s : System N A} {β : Aut A} {K : Subgroup N} {M r : ℕ} {e v : ℕ → A}

variable (h : Sweep s β K M r e v)
include h

lemma DC (hr : 0 < r) :
    D M r e v * C M e v = 1 + ∑ i ∈ range r, piece M e v (i+1) (angle r (i+1)) := by
  let f (i : ℕ) := piece M e v i (angle r i)
  have he : ∑ i ∈ range r, f i = (∑ i ∈ range r, f (i+1)) + f 0 := by
    have hh := Finset.sum_range_succ' f r
    rw [Finset.sum_range_succ, show f r = 0 by unfold f; rw [angle_end,piece,change_zero],
      add_zero] at hh
    exact hh
  have hh : (1+f 0) * C M e v = 1 := by
    change (1+piece M e v 0 (angle r 0)) * _ = _
    rw [angle_zero hr]
    exact (h.plane 0 (Nat.zero_le _)).rotation_cancel _
  have hz : (∑ i ∈ range r, f (i+1)) * C M e v = ∑ i ∈ range r, f (i+1) := by
    rw [C,mul_add,mul_one,Finset.sum_mul]
    have hn (i : ℕ) (hi : i ∈ range r) : f (i+1) * piece M e v 0 (π/2) = 0 :=
      h.p_orth (mem_range.mp hi) (Nat.zero_le _) (Nat.succ_ne_zero i) _ _
    rw [Finset.sum_eq_zero hn,add_zero]
  change (1+∑ i ∈ range r, f i) * C M e v = 1+∑ i ∈ range r, f (i+1)
  rw [he,add_comm _ (f 0),← add_assoc,add_mul,hh,hz]

lemma p_diff_orth {i j : ℕ} (hi : i ≤ r) (hj : j ≤ r) (he : i ≠ j) (a b c d : ℝ) :
    IsStarOrtho (piece M e v i a - piece M e v i b)
      (piece M e v j c - piece M e v j d) := by
  have h1 := h.plane i hi
  have h2 := h.plane j hj
  apply ortho_meet h1.support h2.support (h.disjoint i j hi hj he)
  · rw [piece,piece,sub_mul,h1.right_change,h1.right_change]
  · rw [piece,piece,mul_sub,h1.left_change,h1.left_change]
  · rw [piece,piece,sub_mul,h2.right_change,h2.right_change]
  · rw [piece,piece,mul_sub,h2.left_change,h2.left_change]

lemma distance (hr : 0 < r) : ‖D M r e v * C M e v - β (D M r e v)‖ ≤ π/r := by
  rw [h.DC hr,h.D_image,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
  apply norm_partial (by positivity)
  · intro i hi j hj he
    exact h.p_diff_orth (mem_range.mp hi) (mem_range.mp hj) (by omega) _ _ _ _
  · intro i hi
    apply ((h.plane (i+1) (mem_range.mp hi)).change_lip _ _).trans
    rw [angle_step,abs_of_nonneg (by positivity)]
    exact le_of_eq (by ring)

lemma close (hr : 0 < r) :
    ∃ (w : A) (hw : w ∈ unitary A), Central s K w ∧
      Ad hw * β * Ad h.D_unit = Ad h.D_unit * (Ad h.C_unit * β) ∧ ‖w-1‖ ≤ π/r := by
  obtain ⟨w,hw,rfl,he,hn⟩ := twist_control h.D_unit h.C_unit β
  exact ⟨_,hw,(h.D_center.mul h.C_center).mul h.D_image_center.adj,he,hn.trans (h.distance hr)⟩

end Sweep
end
end EW
