module

public import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
public import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
public import Mathlib.Analysis.CStarAlgebra.Projection
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.FinCases
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Isometric
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Algebra.Order.Module.PositiveLinearMap

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section
open scoped CStarAlgebra ComplexOrder

variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

lemma neg_compress {x : A} (hx : IsSelfAdjoint x) :
    ∃ c : A, star c * x * c = -(star (x⁻) * x⁻) := by
  let c := CFC.sqrt x⁻
  have hc : star c = c := (CFC.sqrt_nonneg _).star_eq
  have hs : c * c = x⁻ := CFC.sqrt_mul_sqrt_self _ (CFC.negPart_nonneg _)
  have hn := (CFC.negPart_nonneg x).star_eq
  have h : x⁺ * c = 0 := by
    apply mul_star_self_eq_zero.mp
    rw [star_mul,hc,← mul_assoc,mul_assoc _ c c,hs,CFC.posPart_mul_negPart,zero_mul]
  refine ⟨c,?_⟩
  have ht := CFC.posPart_sub_negPart x hx
  calc
    star c * x * c = c * (x⁺ - x⁻) * c := by rw [ht,hc]
    _ = -(star (x⁻) * x⁻) := by
      rw [mul_assoc,sub_mul,h,zero_sub,mul_neg,hn]
      congr 1
      calc
        c * (x⁻ * c) = c * ((c*c) * c) := by rw [hs]
        _ = (c*c) * (c*c) := by simp only [mul_assoc]
        _ = _ := by rw [hs]

lemma pos_of_neg_zero {x : A} (hx : IsSelfAdjoint x) (h : x⁻ = 0) : 0 ≤ x :=
  (CFC.negPart_eq_zero_iff x hx).mp h

lemma pos_square {x : A} (hx : 0 ≤ x) : ∃ c : A, x = star c * c :=
  CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx

lemma column_zero {ι : Type*} [Fintype ι] (v : ι → A)
    (h : ∑ i, star (v i)*v i ≤ 0) (i : ι) : v i = 0 := by
  have hp (k : ι) (_ : k ∈ Finset.univ) := star_mul_self_nonneg (v k)
  exact star_mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hp).mp
    (le_antisymm h (Finset.sum_nonneg hp)) i (Finset.mem_univ _))

lemma matrix_pos {ι : Type*} [Fintype ι] [DecidableEq ι] (M : CStarMatrix ι ι A)
    (hs : IsSelfAdjoint M)
    (h : ∀ b : ι → A, 0 ≤ ∑ i, ∑ j, star (b i) * M i j * b j) : 0 ≤ M := by
  obtain ⟨c,hc⟩ := neg_compress hs
  apply pos_of_neg_zero hs
  apply CStarMatrix.ext
  intro i j
  have hd : 0 ≤ (star c * M * c) j j := by
    rw [mul_assoc]
    simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, Finset.mul_sum, ← mul_assoc]
    exact h (fun i => c i j)
  rw [hc,CStarMatrix.neg_apply,CStarMatrix.mul_apply,neg_nonneg] at hd
  simp only [CStarMatrix.star_apply] at hd
  exact column_zero _ hd i

def Gram (f : A →ₗ[ℂ] B) : Prop :=
  ∀ (n : ℕ) (a : Fin n → A) (b : Fin n → B),
    0 ≤ ∑ i, ∑ j, star (b i) * f (star (a i) * a j) * b j

namespace Gram
variable {f : A →ₗ[ℂ] B} (h : Gram f)
include h

omit [StarOrderedRing B] in
lemma pos {x : A} (hx : 0 ≤ x) : 0 ≤ f x := by
  obtain ⟨a,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
  simpa using h 1 (fun _ => a) (fun _ => 1)

lemma star_eq (x : A) : f (star x) = star (f x) := by
  obtain ⟨a,ha,_,he⟩ := CStarAlgebra.exists_sum_four_nonneg x
  rw [he]
  simp only [star_sum, star_smul, map_smul, map_sum,
    fun i => (ha i).star_eq,fun i => (h.pos (ha i)).star_eq]

lemma matrix (n : ℕ) (M : CStarMatrix (Fin n) (Fin n) A) (hM : 0 ≤ M) :
    0 ≤ M.map f := by
  apply matrix_pos
  · apply CStarMatrix.ext
    intro i j
    rw [CStarMatrix.star_apply,CStarMatrix.map_apply,← h.star_eq,← CStarMatrix.star_apply,
      hM.star_eq,CStarMatrix.map_apply]
  · intro b
    obtain ⟨c,rfl⟩ := pos_square hM
    simp only [CStarMatrix.map_apply,CStarMatrix.mul_apply,CStarMatrix.star_apply,
      map_sum,Finset.mul_sum,Finset.sum_mul]
    conv_rhs =>
      enter [2,i]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_nonneg (fun k _ => h n (fun i => c k i) b)

def cp : A →CP B := { f with map_cstarMatrix_nonneg' := h.matrix }

end Gram
end
end EW
