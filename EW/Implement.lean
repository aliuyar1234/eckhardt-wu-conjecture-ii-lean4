module

public import EW.Phases

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section

variable {N : Type} [Group N] {A : Type*} [CStarAlgebra A]

namespace Rich
variable (h : Rich N)
include h

lemma implement (α : MulAut N) (K : Subgroup N) [Finite K] :
    ∃ b : N, ∀ x ∈ K, b*x*b⁻¹ = α x := by
  obtain ⟨b,hb⟩ := h.hom K K.subtype (α.toMonoidHom.comp K.subtype)
    K.subtype_injective (α.injective.comp K.subtype_injective)
  exact ⟨b,fun x hx => by
    have hh : b*x = α x*b := hb ⟨x,hx⟩
    rw [hh,mul_inv_cancel_right]⟩

lemma implement_set (α : MulAut N) (s : Set N) (hs : s.Finite) :
    ∃ b : N, ∀ x ∈ s, b*x*b⁻¹ = α x := by
  let K := Subgroup.closure s
  have : Finite K := h.localFinite _ hs
  obtain ⟨b,hb⟩ := h.implement α K
  exact ⟨b,fun _ hx => hb _ (Subgroup.subset_closure hx)⟩

lemma power_unit (s : System N A) (g : N) : (spectrum ℂ (s.u g)).Finite := by
  let K := Subgroup.closure ({g} : Set N)
  have : Finite K := h.localFinite _ (Set.finite_singleton _)
  let x : K := ⟨g,Subgroup.subset_closure rfl⟩
  obtain ⟨m,hm,he⟩ := (isOfFinOrder_of_finite x).exists_pow_eq_one
  have hg : g^m = 1 := congrArg Subtype.val he
  exact power_spectrum hm (by rw [← map_pow,hg,map_one])

lemma cfc_mem (s : System N A) {x : A} (hx : x ∈ s.C) (f : ℂ → ℂ) : cfc f x ∈ s.C := by
  obtain ⟨t,ht,he⟩ := coeff_capture s.u s.unit hx
  let K := Subgroup.closure t
  have : Finite K := h.localFinite _ ht
  exact s.DC K (_root_.cfc_mem (𝕜' := ℂ) f (he K Subgroup.subset_closure))

lemma long_implement (α : MulAut N) (K : Subgroup N) [Finite K] (r : ℕ) :
    ∃ (P : Subgroup N) (_ : Finite P) (_ : K ≤ P) (b : P),
      ∀ x ∈ K, ∀ i ≤ r, ∀ j ≤ r,
      (b.val^j * (α^i).symm x * (b.val^j)⁻¹) = (α^j) ((α^i).symm x) := by
  let S := Set.range (fun w : K × Fin (r+1) × Fin (r+1) =>
    (α^w.2.2.val) ((α^w.2.1.val).symm w.1.val))
  have hs : S.Finite := Set.finite_range _
  obtain ⟨b,hb⟩ := h.implement_set α S hs
  let P := Subgroup.closure (insert b (K : Set N))
  have : Finite P := h.localFinite _ ((Set.toFinite (K : Set N)).insert b)
  refine ⟨P,this,fun _ hx => Subgroup.subset_closure (.inr hx),
    ⟨b,Subgroup.subset_closure (.inl rfl)⟩,?_⟩
  intro x hx i hi j hj
  change b^j * _ * (b^j)⁻¹ = _
  induction j with
  | zero => rw [pow_zero,pow_zero,one_mul,inv_one,mul_one]; rfl
  | succ j ih =>
    have hh := hb ((α^j) ((α^i).symm x)) ⟨(⟨x,hx⟩,⟨i,by omega⟩,⟨j,by omega⟩),rfl⟩
    rw [pow_succ',pow_succ' α,MulAut.mul_apply,mul_inv_rev]
    calc
      _ = b * (b^j*(α^i).symm x*(b^j)⁻¹) * b⁻¹ := by simp only [mul_assoc]
      _ = _ := by rw [ih (by omega),hh]

end Rich

structure Plan (α : MulAut N) (K P : Subgroup N) (b : P) (r : ℕ) : Prop where
  le : K ≤ P
  action : ∀ x ∈ K, ∀ i ≤ r, ∀ j ≤ r,
    b.val^j * (α^i).symm x * (b.val^j)⁻¹ = (α^j) ((α^i).symm x)

namespace Plan
variable {α : MulAut N} {K P : Subgroup N} {b : P} {r : ℕ} (h : Plan α K P b r)
include h

lemma back {x : N} (hx : x ∈ K) {i : ℕ} (hi : i ≤ r) :
    (b.val^i)⁻¹ * x * b.val^i = (α^i).symm x := by
  have he := h.action x hx i hi i hi
  rw [MulEquiv.apply_symm_apply] at he
  exact (show (MulAut.conj (b.val^i)).symm x = _ by
    rw [MulAut.conj_symm_apply]
    conv_lhs => rw [← he]
    simp only [mul_assoc,inv_mul_cancel,mul_one,inv_mul_cancel_left])

lemma finish [Finite P] (hr : Rich N) {m : ℕ} (hm : m ≤ r) :
    ∃ w : N, (∀ g : P, w*((b.val^m)⁻¹*g.val*b.val^m)*w⁻¹ = (α^m).symm g.val) ∧
      ∀ x ∈ K, ∀ i ≤ m, Commute w ((α^i).symm x) := by
  obtain ⟨v,hv⟩ := hr.implement (α^m).symm P
  let d := b.val^m
  have he (y : N) : v*d*y*(v*d)⁻¹ = v*(d*y*d⁻¹)*v⁻¹ := by rw [mul_inv_rev]; simp only [mul_assoc]
  refine ⟨v*d,fun g => ?_,fun x hx i hi => ?_⟩
  · rw [he]
    change v*(d*(d⁻¹*g.val*d)*d⁻¹)*v⁻¹ = _
    rw [← mul_assoc d, mul_inv_cancel_left,mul_inv_cancel_right,hv _ g.property]
  · have hd : (α^i).symm x ∈ P := by
      rw [← h.back hx (hi.trans hm)]
      exact P.mul_mem (P.mul_mem (P.inv_mem (P.pow_mem b.property i)) (h.le hx)) (P.pow_mem b.property i)
    have h' : d*(α^i).symm x*d⁻¹ ∈ P := by
      have hh : d ∈ P := P.pow_mem b.property m
      exact P.mul_mem (P.mul_mem hh hd) (P.inv_mem hh)
    rw [commute_iff_eq,← mul_inv_eq_iff_eq_mul,he,hv _ h',
      show d*(α^i).symm x*d⁻¹ = _ from h.action x hx _ (hi.trans hm) m hm,
      MulEquiv.symm_apply_apply]

end Plan
end
end EW
