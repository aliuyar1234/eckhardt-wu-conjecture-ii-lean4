module

public import EW.Coefficients

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section

variable {N : Type} [Group N] {A : Type*} [CStarAlgebra A]

open scoped ComplexOrder

structure Delta (U : N →* A) (τ : A →ₗ[ℂ] ℂ) : Prop where
  one : τ 1 = 1
  other : ∀ g ≠ 1, τ (U g) = 0

variable {U : N →* A} {τ : A →ₗ[ℂ] ℂ} (hU : ∀ g, U g ∈ unitary A) (hd : Delta U τ)

include hd hU in
lemma Delta.orthogonal (g h : N) [DecidableEq N] :
    τ (star (U g) * U h) = if h = g then 1 else 0 := by
  by_cases hh : h = g
  · subst h
    rw [show star (U g)*U g = 1 from (hU g).1,hd.one,ite_eq_left rfl]
  · rw [← unit_inv hU,← map_mul U,hd.other _ (fun e => hh (by simpa using congrArg (g * ·) e)),ite_eq_right hh]

include hd hU in
lemma Delta.coeff_inner [Fintype N] (f : N → ℂ) (i : N) :
    τ (star (U i) * (∑ j, f j • U j)) = f i := by
  classical
  simp only [Finset.mul_sum,mul_smul_comm,map_sum,map_smul,hd.orthogonal hU]
  simp

include hd hU in
lemma Delta.faithful_finite [Finite N] {x : A} (hx : x ∈ lin U hU) (he : τ (star x*x) = 0) :
    x = 0 := by
  let := Fintype.ofFinite N
  obtain ⟨f,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp ((mem_lin U hU).mp hx)
  have he' : (∑ i, star (f i)*f i) = 0 := by
    simpa only [star_sum,star_smul,Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,
      hd.coeff_inner hU,smul_eq_mul] using he
  have hh (i : N) := column_zero f he'.le i
  simp only [hh,zero_smul,Finset.sum_const_zero]

include hd hU in
lemma Delta.faithful (hl : LF N) {x : A} (hx : x ∈ lin U hU) (he : τ (star x*x) = 0) :
    x = 0 := by
  obtain ⟨s,hs,h⟩ := coeff_capture U hU hx
  let K := Subgroup.closure s
  have : Finite K := hl s hs
  have hh : Delta (U.comp K.subtype) τ := ⟨hd.one,fun g hg => hd.other g.val
    (fun h => hg (Subtype.ext h))⟩
  exact hh.faithful_finite (fun g => hU g.val) (h K Subgroup.subset_closure) he

include hd hU in
lemma Delta.faithful_on (hl : LF N) {D : StarSubalgebra ℂ A} (h : D ≤ lin U hU)
    [IsClosed (D : Set A)] : FaithfulOn τ D.subtype :=
  fun x he => Subtype.ext (hd.faithful hU hl (h x.property) he)

include hd in
lemma Delta.comp {M : Type} [Group M] {f : M →* N} (hf : Function.Injective f) :
    Delta (U.comp f) τ :=
  ⟨hd.one,fun g hg => hd.other (f g) (fun h => hg (hf (h.trans (map_one f).symm)))⟩

end
end EW
