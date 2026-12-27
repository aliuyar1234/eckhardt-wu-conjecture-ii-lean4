module

public import EW.Polar

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section

variable {N : Type} [Group N] {A : Type*} [CStarAlgebra A]

variable {I : Type*} [Fintype I]

def avg (f : I → A) : A := (Fintype.card I : ℂ)⁻¹ • ∑ i, f i

lemma avg_const [Nonempty I] (x : A) : avg (fun _ : I => x) = x := by
  rw [avg,Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℂ,inv_smul_smul₀]
  exact_mod_cast Fintype.card_pos.ne'

lemma avg_perm (f : I → A) (e : Equiv.Perm I) : avg (fun i => f (e i)) = avg f := by
  rw [avg,avg,Equiv.sum_comp e]

lemma avg_eq {J : Type*} [Fintype J] {f : I → A} {g : J → A} (e : I ≃ J)
    (h : ∀ i, f i = g (e i)) : avg f = avg g := by
  rw [avg,avg,Fintype.card_congr e,Fintype.sum_equiv e _ _ h]

lemma avg_in {f : I → A} {D : StarSubalgebra ℂ A} (h : ∀ i, f i ∈ D) : avg f ∈ D :=
  D.smul_mem (sum_mem (fun i _ => h i)) _

lemma avg_mul (f : I → A) (x : A) : avg f * x = avg (fun i => f i*x) := by
  rw [avg,avg,smul_mul_assoc,Finset.sum_mul]

lemma mul_avg (x : A) (f : I → A) : x * avg f = avg (fun i => x*f i) := by
  rw [avg,avg,mul_smul_comm,Finset.mul_sum]

lemma star_avg (f : I → A) : star (avg f) = avg (fun i => star (f i)) := by
  rw [avg,avg,star_smul,star_sum,Complex.star_def,map_inv₀,map_natCast]

lemma action_avg (β : Aut A) (f : I → A) : β (avg f) = avg (fun i => β (f i)) := by
  rw [avg,avg,map_smul,map_sum]

lemma avg_close [Nonempty I] {f : I → A} {x : A} {ε : ℝ} (h : ∀ i, ‖f i-x‖ < ε) :
    ‖avg f-x‖ < ε := by
  have he : avg f - x = avg (fun i => f i - x) := by
    calc
      _ = avg f - avg (fun _ : I => x) := by rw [avg_const]
      _ = _ := by rw [avg,avg,avg,Finset.sum_sub_distrib,smul_sub]
  rw [he,avg,norm_smul,norm_inv,Complex.norm_natCast,inv_mul_lt_iff₀ (by
    exact_mod_cast (Fintype.card_pos (α := I)))]
  exact lt_of_le_of_lt (norm_sum_le _ _) (by
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => h i))

lemma norm_left_le {x : A} (hx : ‖x‖ ≤ 1) (y : A) : ‖x*y‖ ≤ ‖y‖ :=
  (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hx)

lemma norm_right_le (x : A) {y : A} (hy : ‖y‖ ≤ 1) : ‖x*y‖ ≤ ‖x‖ :=
  (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hy)

lemma near_symm {x y : A} (hx : x ∈ unitary A) : ‖y * star x - 1‖ ≤ ‖x-y‖ := by
  have he : y * star x - 1 = (y-x)*star x := by rw [sub_mul,Unitary.mul_star_self_of_mem hx]
  rw [he,norm_sub_rev x]
  exact norm_right_le _ (norm_unit_le (Unitary.star_mem hx))

variable [Fintype N] {f g : N →* A} (hf : ∀ a, f a ∈ unitary A) (hg : ∀ a, g a ∈ unitary A)

def matchAvg (f g : N →* A) := avg (fun a => g a * star (f a))

include hf in
lemma match_move (a : N) : matchAvg f g * f a = g a * matchAvg f g := by
  rw [matchAvg,avg_mul,mul_avg]
  apply avg_eq (Equiv.mulLeft a⁻¹)
  intro x
  change g x * star (f x) * f a = g a * (g (a⁻¹*x) * star (f (a⁻¹*x)))
  rw [← mul_assoc (g a),← map_mul g,mul_inv_cancel_left,map_mul f,unit_inv hf,star_mul,
    star_star,mul_assoc]

include hf hg in
lemma match_move_star (a : N) : star (matchAvg f g) * g a = f a * star (matchAvg f g) := by
  have h := congrArg star (match_move (g := g) hf a⁻¹)
  rw [star_mul,star_mul,unit_inv hf,unit_inv hg,star_star,star_star] at h
  exact h.symm

include hf in
lemma match_near {ε : ℝ} (h : ∀ a, ‖f a-g a‖ < ε) : ‖matchAvg f g-1‖ < ε :=
  avg_close (fun a => lt_of_le_of_lt (near_symm (hf a)) (h a))

end
end EW
