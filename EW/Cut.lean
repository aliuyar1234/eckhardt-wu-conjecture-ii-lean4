module

public import EW.Join

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section

variable {N : Type} [Group N] {A : Type*} [CStarAlgebra A]

lemma cut_unit {p v : A} (hp : IsStarProjection p) (hv : v ∈ unitary A) (hc : Commute v p) :
    1-p + v*p ∈ unitary A := by
  have hh : (1-p)*(v*p) = 0 := by rw [hc.eq,← mul_assoc,hp.cancel_left,zero_mul]
  have hh' : v*p*(1-p) = 0 := by rw [mul_assoc,hp.cancel_right,mul_zero]
  have hi : star (v*p)*(1-p) = 0 := by
    simpa only [star_mul,hp.one_sub.star_eq,star_zero] using congrArg star hh
  have hj : (1-p)*star (v*p) = 0 := by
    simpa only [star_mul,hp.one_sub.star_eq,star_zero] using congrArg star hh'
  constructor
  · rw [star_add,hp.one_sub.star_eq,add_mul,mul_add,mul_add,hp.one_sub.idem,
      (contract_unit hv hp).init,hh,hi,zero_add,add_zero,sub_add_cancel]
  · rw [star_add,hp.one_sub.star_eq,add_mul,mul_add,mul_add,hp.one_sub.idem,
      range_unit hv hp,ad_fix hv hc,hh',hj,zero_add,add_zero,sub_add_cancel]

namespace System
variable (s : System N A) {E F K : Subgroup N}

lemma cut [Finite F] [Finite K] (hF : F ≤ K) {v : A} (hv : v ∈ unitary A)
    (hi : v ∈ s.C) (hc : Central s F v) (he : Ad hv (s.θ (s.e K)) = s.e K) :
    ∃ (z : A) (hz : z ∈ unitary A), z ∈ s.C ∧ Central s F z ∧
      z * s.p F = s.p F ∧ (Ad hz*s.θ) (s.p K) = s.p K := by
  have hf := hc _ (s.e_mem F)
  have hz : s.p F + v*s.e F ∈ unitary A := cut_unit (s.e_proj F) hv hf
  have hfc : Central s F (s.e F) := fun _ hx => s.e_comm F hx
  have hpc : Central s F (s.p F) := fun _ hx => s.p_comm F hx
  have hh : s.e F*s.θ (s.e K) = s.θ (s.e K) := by
    apply EquivLike.injective (Ad hv)
    rw [map_mul,ad_fix hv hf,he,s.e_mono F hF]
  have hl := (s.e_proj F).sub_rev (s.e_proj K) (s.e_mono F hF)
  have hf' : s.p F * s.θ (s.e K) = 0 := by rw [p,sub_mul,one_mul,hh,sub_self]
  have hl' : s.e K * s.p F = 0 := by rw [p,mul_sub,mul_one,hl,sub_self]
  refine ⟨_,hz,s.C.add_mem (s.DC F (s.p_mem F)) (s.C.mul_mem hi (s.DC F (s.e_mem F))),
    hpc.add (hc.mul hfc),?_,?_⟩
  · rw [add_mul,(s.p_proj F).idem,mul_assoc,show s.e F*s.p F = 0 from (s.e_proj F).cancel_right,
      mul_zero,add_zero]
  · change (Ad hz*s.θ) (1-s.e K) = 1-s.e K
    rw [map_sub,map_one,StarAlgEquiv.mul_apply]
    congr 1
    apply (ad_iff hz).mpr
    rw [add_mul,hf',zero_add,mul_assoc,hh,(ad_iff hv).mp he,mul_add,hl',zero_add,
      hf.eq,← mul_assoc,hl]

lemma fixing (hr : Rich N) (F : Subgroup N) [Finite F] (l : Lamps F) :
    ∃ (K : Subgroup N) (_ : Finite K) (_ : IsSimpleGroup K) (z : A) (hz : z ∈ unitary A),
      F ≤ K ∧ (∀ g, l.u g ∈ K) ∧ z ∈ s.C ∧ Central s F z ∧
      z * s.p F = s.p F ∧ (Ad hz*s.θ) (s.p K) = s.p K := by
  have ha := (Set.toFinite (F : Set N)).image s.α.symm
  obtain ⟨t,ht⟩ := hr.implement_set s.α _ ha
  obtain ⟨K,hK,hs,_,hk⟩ := hr.simpleOver _
    (((Set.toFinite (F : Set N)).union ha).union (Set.finite_range l.u) |>.insert t)
  have hF : F ≤ K := fun _ hx => hk (.inr (.inl (.inl hx)))
  have htK : t ∈ K := hk (.inl rfl)
  obtain ⟨b,hb⟩ := hr.implement s.α K
  let g := t*b⁻¹
  have hc : Central s F (s.u g) := by
    apply Central.of_group
    intro x hx
    have hy : s.α.symm x ∈ s.α.symm '' (F : Set N) := ⟨x,hx,rfl⟩
    have h1 := ht _ hy
    have h2 := hb (s.α.symm x) (hk (.inr (.inl (.inr hy))))
    rw [MulEquiv.apply_symm_apply] at h1 h2
    have h3 : b⁻¹*x*b = s.α.symm x := by
      conv_lhs => rw [← h2]
      rw [mul_assoc b,inv_mul_cancel_left,inv_mul_cancel_right]
    rw [commute_iff_eq,← map_mul,← map_mul]
    apply congrArg s.u
    rw [← mul_inv_eq_iff_eq_mul]
    unfold g
    rw [mul_inv_rev,inv_inv,mul_assoc t,mul_assoc t,← mul_assoc (b⁻¹*x),h3,← mul_assoc,h1]
  have he : Ad (s.unit g) (s.θ (s.e K)) = s.e K := by
    let := Fintype.ofFinite K
    have hh : Ad (s.unit b) (s.e K) = s.θ (s.e K) := by
      rw [s.e_avg,action_avg,action_avg]
      congr 1
      funext i
      rw [ad_group s.unit,hb _ i.property,s.act]
    rw [← hh,← StarAlgEquiv.mul_apply,← ad_product (s.unit g) (s.unit b)]
    apply ad_fix
    rw [← map_mul s.u,show g*b = t from inv_mul_cancel_right t b]
    exact (s.e_comm K (s.memD htK)).symm
  obtain ⟨z,hz,hz',hc',hp,hp'⟩ := s.cut hF (s.unit g) (s.mem g) hc he
  exact ⟨K,hK,hs,z,hz,hF,fun x => hk (.inr (.inr ⟨x,rfl⟩)),hz',hc',hp,hp'⟩

end System
end
end EW
