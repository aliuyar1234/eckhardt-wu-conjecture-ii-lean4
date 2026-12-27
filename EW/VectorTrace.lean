module

public import EW.Reduced
public import EW.Faithful

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section

open scoped ComplexOrder CStarAlgebra InnerProductSpace Classical

variable {G : Type} [Group G]

variable {A : Type*} [CStarAlgebra A] {U : G →* A} {τ : A →ₗ[ℂ] ℂ}

lemma Delta.swap (hd : Delta U τ) (x y : G) : τ (U x * U y) = τ (U y * U x) := by
  rw [← map_mul,← map_mul]
  by_cases h : x*y = 1
  · rw [h,mul_eq_one_comm.mp h]
  · rw [hd.other _ h,hd.other _ (mt mul_eq_one_comm.mpr h)]

lemma tracial_move (ht : Continuous τ)
    (hu : Dense (Submodule.span ℂ (Set.range U) : Set A)) {y : A}
    (hy : ∀ a, τ (U a * y) = τ (y * U a)) (x : A) : τ (x*y) = τ (y*x) := by
  exact dense_linear hu (f := τ.comp (LinearMap.mulRight ℂ y))
    (g := τ.comp (LinearMap.mulLeft ℂ y)) (ht.comp (continuous_id.mul continuous_const))
    (ht.comp (continuous_const.mul continuous_id)) hy x

lemma Delta.comm (hd : Delta U τ) (ht : Continuous τ)
    (hu : Dense (Submodule.span ℂ (Set.range U) : Set A)) (x y : A) :
    τ (x*y) = τ (y*x) :=
  tracial_move ht hu (fun a => (tracial_move ht hu (fun b => hd.swap b a) y).symm) x

def entry (x y : G) : Operators G →L[ℂ] ℂ :=
  (innerSL ℂ (ket x)).comp (ContinuousLinearMap.apply ℂ (Space G) (ket y))

omit [Group G] in
lemma entry_apply (x y : G) (a : Operators G) : entry x y a = ⟪ket x,a (ket y)⟫_ℂ := rfl

variable (π : A →⋆ₐ[ℂ] Operators G)

def vecTrace : A →ₗ[ℂ] ℂ :=
  (entry (1:G) 1).toLinearMap.comp π.toAlgHom.toLinearMap

lemma vecTrace_apply (a : A) : vecTrace π a = ⟪ket (1:G),π a (ket 1)⟫_ℂ := rfl

lemma vecTrace_cont : Continuous (vecTrace π) :=
  (entry (1:G) 1).continuous.comp (map_continuous π)

omit [Group G] in
lemma entry_square (x y : G) (a b : Operators G) :
    entry x y (star a * b) = ⟪a (ket x),b (ket y)⟫_ℂ := by
  rw [entry_apply,ContinuousLinearMap.star_eq_adjoint]
  exact ContinuousLinearMap.adjoint_inner_right _ _ _

lemma vecTrace_pos (a : A) : 0 ≤ vecTrace π (star a * a) := by
  change 0 ≤ entry (1:G) 1 (π _)
  rw [map_mul,map_star,entry_square,inner_self_eq_norm_sq_to_K,← map_pow]
  exact RCLike.ofReal_nonneg.mpr (sq_nonneg _)

lemma vecTrace_star (a : A) : vecTrace π (star a) = star (vecTrace π a) := by
  rw [vecTrace_apply,vecTrace_apply,map_star,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right,← starRingEnd_apply,inner_conj_symm]

lemma vecTrace_delta (hπ : ∀ g, π (U g) = regular G g) : Delta U (vecTrace π) := by
  constructor
  · rw [vecTrace_apply,map_one,← map_one (regular G),reg_entry,one_mul,ite_eq_left rfl]
  · intro g hg
    rw [vecTrace_apply,hπ,reg_entry,mul_one,ite_eq_right (Ne.symm hg)]

lemma vecTrace_tracial (hπ : ∀ g, π (U g) = regular G g)
    (hd : Dense (Submodule.span ℂ (Set.range U) : Set A)) : Tracial (vecTrace π) :=
  ⟨vecTrace_pos π,vecTrace_star π,(vecTrace_delta π hπ).comm (vecTrace_cont π) hd⟩

end
end EW
