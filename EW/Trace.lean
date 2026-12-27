module

public import EW.Rank
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section
open scoped CStarAlgebra ComplexOrder

variable {A B : Type*} [CStarAlgebra A]
  [CStarAlgebra B]

structure Tracial (τ : A →ₗ[ℂ] ℂ) : Prop where
  pos : ∀ a, 0 ≤ τ (star a * a)
  star_eq : ∀ a, τ (star a) = star (τ a)
  comm : ∀ a b, τ (a*b) = τ (b*a)

def FaithfulOn (τ : A →ₗ[ℂ] ℂ) (σ : B →⋆ₐ[ℂ] A) : Prop :=
  ∀ x : B, τ (star (σ x) * σ x) = 0 → x = 0

def pairing (τ : A →ₗ[ℂ] ℂ) (σ : B →⋆ₐ[ℂ] A) : A →ₗ[ℂ] (B →ₗ[ℂ] ℂ) where
  toFun x := τ.comp ((LinearMap.mulRight ℂ x).comp σ.toAlgHom.toLinearMap)
  map_add' x y := by
    apply LinearMap.ext
    intro b
    change τ (σ b * (x+y)) = τ (σ b * x) + τ (σ b * y)
    rw [mul_add,map_add]
  map_smul' c x := by
    apply LinearMap.ext
    intro b
    change τ (σ b * (c • x)) = c • τ (σ b * x)
    rw [mul_smul_comm,map_smul]

variable {τ : A →ₗ[ℂ] ℂ} {σ : B →⋆ₐ[ℂ] A}
variable (ht : Tracial τ) (hf : FaithfulOn τ σ)

include hf in
lemma FaithfulOn.unique {x y : B} (h : ∀ b : B, τ (σ b * σ x) = τ (σ b * σ y)) : x = y := by
  apply eq_of_sub_eq_zero
  apply hf
  have hh := h (star (x-y))
  rw [map_star] at hh
  rw [map_sub σ x y] at *
  rw [mul_sub,map_sub,hh,sub_self]

include hf in
lemma FaithfulOn.expectation [FiniteDimensional ℂ B] :
    ∃ E : A →ₗ[ℂ] B, ∀ b x, τ (σ b * σ (E x)) = τ (σ b * x) := by
  let L := (pairing τ σ).comp σ.toAlgHom.toLinearMap
  have hi : Function.Injective L := by
    intro x y he
    exact hf.unique (fun b => DFunLike.congr_fun he b)
  let e := LinearEquiv.ofBijective L ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Module.finrank_linearMap_self ℂ ℂ B).symm).mp hi⟩
  refine ⟨e.symm.toLinearMap.comp (pairing τ σ), fun b x => ?_⟩
  exact DFunLike.congr_fun (e.apply_symm_apply (pairing τ σ x)) b

include hf ht in
lemma FaithfulOn.positive [PartialOrder B] [StarOrderedRing B] {x : B}
    (hs : IsSelfAdjoint x) (h : ∀ b, 0 ≤ τ (σ (star b * x * b))) : 0 ≤ x := by
  obtain ⟨c,hc⟩ := neg_compress hs
  have hh := h c
  rw [hc,map_neg,map_neg,map_mul,map_star,neg_nonneg] at hh
  exact pos_of_neg_zero hs (hf _ (le_antisymm hh (ht.pos _)))

variable {E : A →ₗ[ℂ] B} (he : ∀ b x, τ (σ b * σ (E x)) = τ (σ b * x))
include hf he in
lemma expect_eq {x : A} {b : B} (hx : ∀ y, τ (σ y * x) = τ (σ y * σ b)) :
    E x = b := hf.unique (fun y => (he y x).trans (hx y))

include hf he in
lemma expect_fix (b : B) : E (σ b) = b := expect_eq hf he (fun _ => rfl)

include hf he ht in
lemma expect_star (x : A) : E (star x) = star (E x) := by
  apply expect_eq hf he
  intro b
  apply star_injective
  rw [← ht.star_eq,← ht.star_eq,star_mul,star_mul,star_star,← map_star,
    ← map_star,star_star,ht.comm,ht.comm (σ (E x)),he]

include he ht in
lemma expect_sandwich (x : A) (b c : B) :
    τ (σ (b * E x * c)) = τ (σ b * x * σ c) := by
  rw [map_mul σ,map_mul σ,ht.comm,ht.comm (_ * x),← mul_assoc,← mul_assoc,← map_mul σ,he]

include hf he ht in
lemma expect_gram [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B] :
    Gram E := by
  intro n a b
  apply FaithfulOn.positive ht hf
  · change star _ = _
    simp only [star_sum,star_mul,star_star,← expect_star ht hf he,mul_assoc]
    rw [Finset.sum_comm]
  intro c
  simp only [Finset.mul_sum,Finset.sum_mul,map_sum]
  have hs (i j : Fin n) : τ (σ (star c * (star (b i) * E (star (a i)*a j) * b j) * c)) =
      τ (star (σ (b i*c)) * (star (a i)*a j) * σ (b j*c)) := by
    rw [← map_star,star_mul,← expect_sandwich ht he]
    simp only [mul_assoc]
  simp only [hs,← map_sum,square_expand]
  exact ht.pos _

end
end EW
