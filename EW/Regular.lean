module

public import EW.Coefficients
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.l2Space

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section

open scoped ComplexOrder CStarAlgebra InnerProductSpace Classical

variable {G : Type} [Group G]

abbrev Space (G : Type) := lp (fun _ : G => ℂ) 2
abbrev Operators (G : Type) := Space G →L[ℂ] Space G
def basisL (G : Type) : HilbertBasis G ℂ (Space G) :=
  .ofRepr (LinearIsometryEquiv.refl ℂ _)

def translate (g : G) : Space G ≃ₗᵢ[ℂ] Space G :=
  ((basisL G).reindex (Equiv.mulLeft g)).repr

lemma translate_apply (g : G) (ξ : Space G) (x : G) :
    translate g ξ x = ξ (g⁻¹*x) := (basisL G).repr_reindex_apply (Equiv.mulLeft g) ξ x

def regular (G : Type) [Group G] : G →* Operators G where
  toFun g := (translate g).toLinearIsometry.toContinuousLinearMap
  map_one' := by
    apply ContinuousLinearMap.ext
    intro ξ
    apply lp.ext
    funext x
    change translate (1:G) ξ x = ξ x
    rw [translate_apply,inv_one,one_mul]
  map_mul' g h := by
    apply ContinuousLinearMap.ext
    intro ξ
    apply lp.ext
    funext x
    change translate (g*h) ξ x = translate g (translate h ξ) x
    rw [translate_apply,translate_apply,translate_apply,mul_inv_rev,mul_assoc]

lemma regular_apply (g : G) (ξ : Space G) (x : G) :
    regular G g ξ x = ξ (g⁻¹*x) := translate_apply _ _ _

lemma regular_unit (g : G) : regular G g ∈ unitary (Operators G) := by
  let e := translate g
  have he : regular G g = e.toLinearIsometry.toContinuousLinearMap := rfl
  have ha : ContinuousLinearMap.adjoint e.toLinearIsometry.toContinuousLinearMap =
      e.symm.toLinearIsometry.toContinuousLinearMap := e.adjoint_eq_symm
  rw [he]
  constructor
  · rw [ContinuousLinearMap.star_eq_adjoint,ha]
    exact ContinuousLinearMap.ext (fun ξ => e.symm_apply_apply ξ)
  · rw [ContinuousLinearMap.star_eq_adjoint,ha]
    exact ContinuousLinearMap.ext (fun ξ => e.apply_symm_apply ξ)

def ket {G : Type} (x : G) : Space G := lp.single 2 x 1

lemma ket_inner {G : Type} (x : G) (ξ : Space G) : ⟪ket x,ξ⟫_ℂ = ξ x := by
  rw [ket,lp.inner_single_left,RCLike.inner_apply,map_one,mul_one]

lemma reg_entry (g x y : G) : ⟪ket x,regular G g (ket y)⟫_ℂ = if x = g*y then 1 else 0 := by
  rw [ket_inner,regular_apply,ket,lp.single_apply,Pi.single_apply,inv_mul_eq_iff_eq_mul]

end
end EW
