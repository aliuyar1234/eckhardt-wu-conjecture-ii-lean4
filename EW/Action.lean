module

public import EW.Faithful
public import Mathlib.Algebra.Star.UnitaryStarAlgAut

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section

variable {N : Type} [Group N] {A : Type*} [CStarAlgebra A]

abbrev Aut (A : Type*) [CStarAlgebra A] := A ≃⋆ₐ[ℂ] A

def Ad {v : A} (hv : v ∈ unitary A) : Aut A := Unitary.conjStarAlgAut ℂ A ⟨v,hv⟩

lemma ad_apply {v : A} (hv : v ∈ unitary A) (x : A) : Ad hv x = v * x * star v := rfl
lemma ad_back {v : A} (hv : v ∈ unitary A) (x : A) : (Ad hv).symm x = star v * x * v := rfl

lemma ad_product {v w : A} (hv : v ∈ unitary A) (hw : w ∈ unitary A) :
    Ad ((unitary A).mul_mem hv hw) = Ad hv * Ad hw :=
  map_mul (Unitary.conjStarAlgAut ℂ A) (⟨v,hv⟩ : unitary A) ⟨w,hw⟩

lemma ad_fix {v : A} (hv : v ∈ unitary A) {x : A} (h : Commute v x) : Ad hv x = x :=
  (commute_unitary_iff_star_right_conjugate hv).mp h

lemma ad_move {v : A} (hv : v ∈ unitary A) (x : A) : Ad hv x * v = v * x := by
  rw [ad_apply,mul_assoc _ (star v),Unitary.star_mul_self_of_mem hv,mul_one]

lemma ad_iff {v x y : A} (hv : v ∈ unitary A) : Ad hv x = y ↔ v*x = y*v := by
  constructor
  · intro h; rw [← h,ad_move]
  · intro h; rw [ad_apply,h,mul_assoc,Unitary.mul_star_self_of_mem hv,mul_one]

lemma ad_mem {v x : A} (hv : v ∈ unitary A) {D : StarSubalgebra ℂ A}
    (hv' : v ∈ D) (hx : x ∈ D) : Ad hv x ∈ D := D.mul_mem (D.mul_mem hv' hx) (D.star_mem' hv')

lemma ad_group {U : N →* A} (hU : ∀ g, U g ∈ unitary A) (g x : N) :
    Ad (hU g) (U x) = U (g*x*g⁻¹) := by
  rw [ad_apply,map_mul,map_mul,unit_inv hU]

lemma ad_auto (β : Aut A) {v : A} (hv : v ∈ unitary A) (x : A) :
    β (Ad hv x) = Ad (Unitary.map_mem β hv) (β x) := by
  rw [ad_apply,map_mul,map_mul,map_star,ad_apply]

lemma permute_commute {x y : A} (β : Aut A) (h : Commute x y) : Commute (β x) (β y) := by
  rw [commute_iff_eq,← map_mul,← map_mul,h.eq]

structure System (N A : Type*) [Group N] [CStarAlgebra A] where
  α : MulAut N
  u : N →* A
  unit : ∀ g, u g ∈ unitary A
  T : A
  uT : T ∈ unitary A
  move : ∀ x, T * u x = u (α x) * T

namespace System
variable (s : System N A)

abbrev θ : Aut A := Ad s.uT
abbrev C := lin s.u s.unit
abbrev D (K : Subgroup N) := coeff s.u s.unit K

lemma mem (g : N) : s.u g ∈ s.C := lin_mem _ _ _
lemma memD {K : Subgroup N} {g : N} (h : g ∈ K) : s.u g ∈ s.D K := in_coeff _ _ h
lemma DC (K : Subgroup N) : s.D K ≤ s.C := coeff_all _ _ K

@[simp] lemma act (x : N) : s.θ (s.u x) = s.u (s.α x) := (ad_iff s.uT).mpr (s.move x)
@[simp] lemma back (x : N) : s.θ.symm (s.u x) = s.u (s.α.symm x) := by
  rw [← StarAlgEquiv.symm_apply_apply s.θ (s.u (s.α.symm x)),s.act,s.α.apply_symm_apply]

lemma act_pow (n : ℕ) (g : N) : (s.θ^n) (s.u g) = s.u ((s.α^n) g) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ n ih => rw [pow_succ',pow_succ' s.α,StarAlgEquiv.mul_apply,MulAut.mul_apply,ih,s.act]

lemma back_pow (n : ℕ) (g : N) : (s.θ^n).symm (s.u g) = s.u ((s.α^n).symm g) := by
  rw [← StarAlgEquiv.symm_apply_apply (s.θ^n) (s.u ((s.α^n).symm g)),s.act_pow,
    MulEquiv.apply_symm_apply]

lemma map_coeff {β : Aut A} {D : StarSubalgebra ℂ A} (h : ∀ g, β (s.u g) ∈ D)
    {x : A} (hx : x ∈ s.C) : β x ∈ D := by
  rw [mem_lin] at hx
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨g,rfl⟩ := hx; exact h _
  | zero => rw [map_zero]; exact D.zero_mem
  | add x y _ _ ih ih' => rw [map_add]; exact D.add_mem ih ih'
  | smul a x _ ih => rw [map_smul]; exact D.smul_mem ih a

lemma forward {x : A} (hx : x ∈ s.C) : s.θ x ∈ s.C :=
  s.map_coeff (fun g => by rw [s.act]; exact s.mem _) hx

lemma backward {x : A} (hx : x ∈ s.C) : s.θ.symm x ∈ s.C :=
  s.map_coeff (fun g => by rw [s.back]; exact s.mem _) hx

lemma twist {v : A} (hv : v ∈ s.C) (m : ℕ) : ∃ w ∈ s.C, (v*s.T)^m = w*s.T^m := by
  induction m with
  | zero => exact ⟨1,s.C.one_mem,by simp⟩
  | succ m ih =>
    obtain ⟨w,hw,h⟩ := ih
    refine ⟨v * s.θ w,s.C.mul_mem hv (s.forward hw),?_⟩
    rw [pow_succ',h,pow_succ',mul_assoc v,mul_assoc v,← mul_assoc s.T w,← mul_assoc (s.θ w) s.T,
      show s.θ w * s.T = s.T * w from ad_move _ _]

end System
end
end EW
