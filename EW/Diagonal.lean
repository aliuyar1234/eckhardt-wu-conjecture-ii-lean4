module

public import EW.Frequencies

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section

variable {N : Type} [Group N] {A : Type*} [CStarAlgebra A]

variable {I : Type*} [Fintype I] {p : I → A} {z : I → ℂ}

def diagonal (p : I → A) (z : I → ℂ) := 1 + ∑ i, (z i-1) • p i

lemma diagonal_mix (p : I → A) (z : I → ℂ) :
    diagonal p z = mix p (fun i => z i • (1:A)) := by
  rw [mix_eq,diagonal]
  simp only [sub_smul,one_smul,mul_sub,mul_smul_comm,mul_one]

lemma diagonal_unit (h : Orth p) (hz : ∀ i, z i ∈ unitary ℂ) : diagonal p z ∈ unitary A := by
  let v (i : I) := z i • (1:A)
  have hc (i : I) : Commute (p i) (v i) := (Commute.one_right _).smul_right _
  have hu (i : I) : v i ∈ unitary A := phase_mul (hz i) (unitary A).one_mem
  have hc' (i : I) : Commute (p i) (star (v i)) :=
    (show Commute (star (p i)) (v i) by rw [(h.proj i).star_eq]; exact hc i).star_right
  rw [diagonal_mix]
  change mix p v ∈ unitary A
  constructor
  · rw [mix_star h hc,mix_mul h hc']
    simp only [fun i => Unitary.star_mul_self_of_mem (hu i),mix_one]
  · rw [mix_star h hc,mix_mul h hc]
    simp only [fun i => Unitary.mul_star_self_of_mem (hu i),mix_one]

lemma diagonal_near (h : Orth p) {ε : ℝ} (he : 0 ≤ ε) (hz : ∀ i, ‖z i - 1‖ ≤ ε) :
    ‖diagonal p z-1‖ ≤ ε := by
  rw [diagonal,add_sub_cancel_left]
  have hc (i : I) : Commute (p i) ((z i-1) • (1:A)) := (Commute.one_right _).smul_right _
  have hn (i : I) : ‖(z i-1) • (1:A)‖ ≤ ε := by
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_unit_le (unitary A).one_mem)).trans (hz i)
  simpa only [mul_smul_comm,mul_one] using h.bound he hn hc

lemma diagonal_act (h : Orth p) (z : I → ℂ) (i : I) {x : A} (hx : p i*x=x) :
    diagonal p z * x = z i • x := by
  classical
  rw [diagonal,add_mul,one_mul,Finset.sum_mul,Fintype.sum_eq_single i]
  · rw [smul_mul_assoc,hx,sub_smul,one_smul,add_sub_cancel]
  · intro j hij
    rw [smul_mul_assoc,zero_mul_meet (h.zero j i hij) (h.proj j).idem hx,smul_zero]

lemma diagonal_right (z : I → ℂ) {x : A} (h : ∀ i, x*p i = 0) : x * diagonal p z = x := by
  simp only [diagonal,mul_add,mul_one,Finset.mul_sum,mul_smul_comm,h,smul_zero,
    Finset.sum_const_zero,add_zero]

lemma diagonal_left (z : I → ℂ) {x : A} (h : ∀ i, p i*x = 0) : diagonal p z * x = x := by
  simp only [diagonal,add_mul,one_mul,Finset.sum_mul,smul_mul_assoc,h,smul_zero,
    Finset.sum_const_zero,add_zero]

lemma diagonal_off (h : Orth p) (z : I → ℂ) {x : A} (hx : IsStarProjection x)
    (ho : ∀ i, x*p i=0) : Commute (diagonal p z) x := by
  rw [commute_iff_eq,diagonal_left z (fun i => hx.orth_rev (h.proj i) (ho i)),diagonal_right z ho]

lemma diagonal_center {s : System N A} {E : Subgroup N} (hc : ∀ i, Central s E (p i))
    (z : I → ℂ) : Central s E (diagonal p z) :=
  Central.one.add (Central.sum (fun i _ => (hc i).smul _))

lemma Frame.diagonal_ad {q : A} {v : I → A} (h : Frame q v) (ho : ∀ i, q*v i = 0)
    (hu : ∀ i, z i ∈ unitary ℂ) (i : I) :
    Ad (diagonal_unit h.ranges hu) (v i) = z i • v i := by
  apply (ad_iff _).mpr
  rw [diagonal_act h.ranges z i (h.col i).range_eq,smul_mul_assoc]
  have hh (j : I) : v i * (v j * star (v j)) = 0 := by
    have he : v i * v j = 0 := by
      conv_lhs => lhs; rw [← (h.col i).right]
      rw [mul_assoc,ho,mul_zero]
    rw [← mul_assoc,he,zero_mul]
  rw [diagonal_right z hh]

end
end EW
