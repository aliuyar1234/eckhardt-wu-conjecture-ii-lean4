module

public import EW.PlaneUnit

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section

variable {A : Type*} [CStarAlgebra A] {I : Type*}

lemma parallel_unit {t : Finset I} {d : I → A} (hu : ∀ i ∈ t, 1+d i ∈ unitary A)
    (ho : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → d i*d j = 0) : 1 + ∑ i ∈ t, d i ∈ unitary A := by
  classical
  induction t using Finset.induction with
  | empty => rw [Finset.sum_empty,add_zero]; exact (unitary A).one_mem
  | insert i t hi ih =>
    have hh := Finset.mem_insert_self i t
    have hc (j : I) (hj : j ∈ t) : j ∈ insert i t := Finset.mem_insert_of_mem hj
    have h := ih (fun j hj => hu j (hc j hj))
      (fun a ha b hb => ho a (hc a ha) b (hc b hb))
    have hz : d i * (∑ j ∈ t, d j) = 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun j hj => ho i hh j (hc j hj) (by rintro rfl; exact hi hj)
    have he : 1 + ∑ j ∈ insert i t, d j = (1 + d i) * (1 + ∑ j ∈ t, d j) := by
      rw [Finset.sum_insert hi,add_mul,one_mul,mul_add,mul_one,hz,add_zero]
      abel
    rw [he]
    exact (unitary A).mul_mem (hu i hh) h

lemma norm_partial {t : Finset I} {d : I → A} {ε : ℝ} (he : 0 ≤ ε)
    (ho : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → IsStarOrtho (d i) (d j))
    (hx : ∀ i ∈ t, ‖d i‖ ≤ ε) : ‖∑ i ∈ t, d i‖ ≤ ε := by
  rw [← Finset.sum_coe_sort t d]
  exact norm_ortho_sum he (fun i j h => ho _ i.property _ j.property (fun e => h (Subtype.ext e)))
    (fun i => hx _ i.property) _

lemma perturb_bound {x y : A} (hx : x ∈ unitary A) :
    ‖x*y - 1‖ ≤ ‖x-1‖ + ‖y-1‖ := by
  have he : x*y-1 = (x-1) + x*(y-1) := by noncomm_ring
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_left_le (norm_unit_le hx) _))

lemma twist_bound {d u : A} (hd : d ∈ unitary A) :
    ‖Ad hd u - 1‖ = ‖u-1‖ := by
  have h := StarAlgEquiv.norm_map (Ad hd) (u-1)
  rwa [map_sub,map_one] at h

lemma inv_action {v : A} (hv : v ∈ unitary A) (β : Aut A) :
    β * Ad hv = Ad (Unitary.map_mem β hv) * β := by
  apply StarAlgEquiv.ext
  exact ad_auto _ _

lemma twist_control {d c : A} (hd : d ∈ unitary A) (hc : c ∈ unitary A) (β : Aut A) :
    ∃ (w : A) (hw : w ∈ unitary A), w = d*c*star (β d) ∧
      Ad hw * β * Ad hd = Ad hd * (Ad hc * β) ∧ ‖w-1‖ ≤ ‖d*c-β d‖ := by
  have hu := Unitary.map_mem β hd
  refine ⟨_,(unitary A).mul_mem ((unitary A).mul_mem hd hc) (Unitary.star_mem hu),rfl,?_,?_⟩
  · rw [mul_assoc,inv_action,← mul_assoc,← ad_product]
    have he : d*c*star (β d) * β d = d*c := by
      rw [mul_assoc,Unitary.star_mul_self_of_mem hu,mul_one]
    rw [show Ad ((unitary A).mul_mem ((unitary A).mul_mem ((unitary A).mul_mem hd hc)
      (Unitary.star_mem hu)) hu) = Ad ((unitary A).mul_mem hd hc) from by
        apply StarAlgEquiv.ext; intro x; rw [ad_apply,ad_apply,he],ad_product,mul_assoc]
  · rw [norm_sub_rev (d*c)]
    exact near_symm hu

end
end EW
