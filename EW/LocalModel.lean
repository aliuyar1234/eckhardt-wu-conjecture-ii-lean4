module

public import EW.Action

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section

variable {N : Type} [Group N] {A : Type*} [CStarAlgebra A]

open SemidirectProduct Multiplicative

def crossed {α : MulAut N} (U : Total α →* A) (hU : ∀ g, U g ∈ unitary A) : System N A where
  α := α
  u := U.comp inl
  unit x := hU _
  T := U (generator α)
  uT := hU _
  move x := by
    change U (generator α) * U (inl x) = U (inl (α x)) * U (generator α)
    rw [← map_mul U,← map_mul U,action_conj,mul_assoc _ (generator α)⁻¹,inv_mul_cancel,mul_one]

lemma nonzero_degree (α : MulAut N) (g : N) (n : ℕ) :
    inl g * generator α^(n+1) ≠ (1:Total α) := by
  intro he
  have hh := congrArg rightHom he
  rw [map_mul,map_pow,map_one] at hh
  change (1:Multiplicative ℤ) * ofAdd 1 ^ (n+1) = 1 at hh
  rw [one_mul,← zpow_natCast,← ofAdd_zsmul] at hh
  have h := congrArg toAdd hh
  simp at h
  omega

variable {α : MulAut N} {U : Total α →* A} {τ : A →ₗ[ℂ] ℂ}
  (hU : ∀ g, U g ∈ unitary A) (hd : Delta U τ)

include hd in
lemma positive_degree {x : A} (hx : x ∈ (crossed U hU).C) (n : ℕ) :
    τ (x * (crossed U hU).T^(n+1)) = 0 := by
  rw [mem_lin] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g,rfl⟩ := hx
    change τ (U (inl g) * U (generator α)^(n+1)) = 0
    rw [← map_pow U,← map_mul U]
    exact hd.other _ (nonzero_degree _ _ _)
  | zero => rw [zero_mul,map_zero]
  | add x y _ _ ih ih' => rw [add_mul,map_add,ih,ih',zero_add]
  | smul a x _ ih => rw [smul_mul_assoc,map_smul,ih,smul_zero]

include hd in
lemma twist_zero {b v : A} (hb : b ∈ (crossed U hU).C) (hv : v ∈ (crossed U hU).C) (n : ℕ) :
    τ (b * (v * (crossed U hU).T)^(n+1)) = 0 := by
  obtain ⟨w,hw,he⟩ := (crossed U hU).twist hv (n+1)
  rw [he,← mul_assoc]
  exact positive_degree hU hd ((crossed U hU).C.mul_mem hb hw) n

namespace System

def Local (s : System N A) : Prop :=
  ∀ (K : Subgroup N) [Finite K] (ε : ℝ), 0 < ε →
  ∃ (P : Type) (_ : Group P) (_ : Finite P) (φ : P →* A) (b : P) (v : A),
    (∀ g, φ g ∈ unitary A) ∧ (∀ g, φ g ∈ s.C) ∧
    (∀ x ∈ K, ∃ g, φ g = s.u x) ∧
    v ∈ unitary A ∧ v ∈ s.C ∧ ‖v-1‖ < ε ∧
    ∀ g, Commute (star (φ b) * v * s.T) (φ g)

lemma approx_product {v x t b : A} (hx : x ∈ unitary A)
    (ht : t ∈ unitary A) (hb : b ∈ unitary A) :
    ‖x*t - x*b*(star b*v*t)‖ ≤ ‖v-1‖ := by
  have he : x*t - x*b*(star b*v*t) = x*((1-v)*t) := by
    rw [mul_assoc x b,← mul_assoc b,← mul_assoc b,Unitary.mul_star_self_of_mem hb,one_mul,
      sub_mul,one_mul,mul_sub]
  rw [he,norm_sub_rev v]
  exact ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_unit_le hx))).trans
    ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (norm_unit_le ht)))

end System

include hd in
theorem local_to_circle (hN : LF N) (hL : (crossed U hU).Local)
    {K : Subgroup N} [Finite K] {S : Set (Total α)}
    (hS : ∀ g ∈ S, ∃ x ∈ K, g = inl x * generator α) : CircleLocal τ U S := by
  intro ε he
  let s := crossed U hU
  obtain ⟨P,_,_,φ,b,v,hφ,hφ',hfix,hv,hv',hn,hc⟩ := hL K ε he
  let D := lin φ hφ
  have hD : D ≤ s.C := lin_le _ _ hφ'
  have hu : star (φ b) * v ∈ unitary A := (unitary A).mul_mem (Unitary.star_mem (hφ b)) hv
  have hw : star (φ b) * v ∈ s.C := s.C.mul_mem (s.C.star_mem' (hφ' b)) hv'
  have hd' : Delta s.u τ := hd.comp inl_injective
  refine ⟨D,inferInstance,inferInstance,D.subtype,star (φ b)*v*s.T,(unitary A).mul_mem hu s.uT,
    hd'.faithful_on s.unit hN hD,fun x => (commute_lin φ hφ hc x.property).symm,
    fun x => twist_zero hU hd (hD x.property) hw,?_⟩
  intro g hg
  obtain ⟨x,hx,rfl⟩ := hS g hg
  obtain ⟨a,ha⟩ := hfix x hx
  refine ⟨⟨φ a * φ b,D.mul_mem (lin_mem φ hφ _) (lin_mem φ hφ _)⟩,
    norm_unit_le ((unitary A).mul_mem (hφ _) (hφ _)),?_⟩
  rw [map_mul U]
  change ‖s.u x*s.T - φ a * φ b * (star (φ b)*v*s.T)‖ < ε
  rw [ha]
  exact lt_of_le_of_lt (System.approx_product (v := v) (s.unit x) s.uT (hφ b)) hn

end
end EW
