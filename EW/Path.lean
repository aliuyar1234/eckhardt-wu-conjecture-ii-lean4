module

public import EW.Support

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section

variable {N : Type} [Group N] {A : Type*} [CStarAlgebra A]

open Real

namespace System

variable (s : System N A) {P K : Subgroup N} {b : P} {r : ℕ}

def Path (K P : Subgroup N) (b : P) (m : ℕ) (f : ℕ → P →* A) : Prop :=
  (∀ i g, s.Conjugate (f i g)) ∧ (∀ g, f m g = f 0 g) ∧
  (∀ i ≤ m, ∀ g : P, g.val ∈ K → f i g = s.u g.val) ∧
  ∀ i g, ‖s.θ (f i g) - f (i+1) (b*g*b⁻¹)‖ ≤ 2*(π / m)

def transport (b : P) (i : ℕ) {v : A} (hv : v ∈ unitary A) : P →* A :=
  ((Ad hv).trans (s.θ^i)).toStarAlgHom.toAlgHom.toMonoidHom.comp
    (s.u.comp ((MulAut.conj (b.val^i)).symm.toMonoidHom.comp P.subtype))

lemma transport_apply (i : ℕ) {v : A} (hv : v ∈ unitary A) (g : P) :
    s.transport b i hv g = (s.θ^i) (Ad hv (s.u ((b.val^i)⁻¹*g.val*b.val^i))) := rfl

lemma transport_conj (i : ℕ) {v : A} (hv : v ∈ unitary A) (hc : v ∈ s.C) (g : P) :
    s.Conjugate (s.transport b i hv g) := by
  rw [transport_apply,ad_auto,s.act_pow]
  exact ⟨_,_,_,s.forward_pow hc i,rfl⟩

lemma transport_diff (i : ℕ) {v w : A} (hv : v ∈ unitary A) (hw : w ∈ unitary A) (g : P) :
    ‖s.θ (s.transport b i hv g) - s.transport b (i+1) hw (b*g*b⁻¹)‖ ≤ 2 * ‖v-w‖ := by
  have he : (b.val^(i+1))⁻¹ * (b*g*b⁻¹).val * b.val^(i+1) = (b.val^i)⁻¹*g.val*b.val^i := by
    rw [pow_succ',mul_inv_rev,Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv]
    simp only [mul_assoc,inv_mul_cancel_left]
  rw [transport_apply,transport_apply,he,pow_succ',StarAlgEquiv.mul_apply,
    ← map_sub,StarAlgEquiv.norm_map,← map_sub,StarAlgEquiv.norm_map]
  exact ad_dist hv hw (norm_unit_le (s.unit _))

lemma path_exists [Finite P] (hr : Rich N) (hp : Plan s.α K P b r)
    {m : ℕ} (hm : 0 < m) (hmr : m ≤ r) : ∃ f, s.Path K P b m f := by
  obtain ⟨w,hw,hc⟩ := hp.finish hr hmr
  have hs := hr.power_unit s w
  have hu (i : ℕ) := walk_unit (s.unit w) hs m i
  have hd (i : ℕ) : walk (s.u w) m i ∈ s.C := hr.cfc_mem s (s.mem w) _
  refine ⟨fun i => s.transport b i (hu i),fun i => s.transport_conj i (hu i) (hd i),?_,?_,?_⟩
  · intro g
    simp only [transport_apply,ad_apply,walk_start (s.unit w),walk_end (s.unit w) hm,
      pow_zero,StarAlgEquiv.one_apply,inv_one,one_mul,mul_one,star_one]
    rw [← unit_inv s.unit,← map_mul s.u,← map_mul s.u,hw,s.act_pow,MulEquiv.apply_symm_apply]
  · intro i hi g hg
    rw [transport_apply,hp.back hg (hi.trans hmr)]
    have hh : Commute (s.u w) (s.u ((s.α^i).symm g.val)) := by
      rw [commute_iff_eq,← map_mul,← map_mul,(hc _ hg i hi).eq]
    rw [ad_fix _ (walk_commute (s.unit w) hh _ _),s.act_pow,MulEquiv.apply_symm_apply]
  · intro i g
    exact (s.transport_diff (b := b) _ (hu i) (hu (i+1)) g).trans
      (mul_le_mul_of_nonneg_left (by rw [norm_sub_rev]; exact walk_step hs hm i) (by norm_num))

end System
end
end EW
