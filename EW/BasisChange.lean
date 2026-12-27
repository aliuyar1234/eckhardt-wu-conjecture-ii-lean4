module

public import EW.Place

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section

variable {N : Type} [Group N] {A : Type*} [CStarAlgebra A]

variable {I : Type} [Fintype I] [DecidableEq I]

structure BasisChange (t : I → I → ℂ) : Prop where
  symm : ∀ a b, t a b = t b a
  col : ∀ a b, (∑ i, star (t i a)*t i b) = if a=b then 1 else 0

def transform (t : I → I → ℂ) (v : I → A) (a : I) := ∑ i, t i a • v i

variable {t : I → I → ℂ} {v : I → A} {p : A} {s : System N A} {E : Subgroup N}

omit [DecidableEq I] in
lemma transform_mem {D : StarSubalgebra ℂ A} (h : ∀ i, v i ∈ D) (t : I → I → ℂ) (a : I) :
    transform t v a ∈ D := sum_mem fun i _ => D.smul_mem (h i) _

omit [DecidableEq I] in
lemma transform_central (h : ∀ i, Central s E (v i)) (t : I → I → ℂ) (a : I) :
    Central s E (transform t v a) := Central.sum fun i _ => (h i).smul _

omit [DecidableEq I] in
lemma transform_kill {x : A} (h : ∀ i, x*v i=0) (t : I → I → ℂ) (a : I) :
    x*transform t v a=0 := by simp only [transform,Finset.mul_sum,mul_smul_comm,h,smul_zero,
    Finset.sum_const_zero]

namespace BasisChange
variable (h : BasisChange t)
include h

lemma dual : BasisChange (fun i j => star (t i j)) := by
  refine ⟨fun i j => congrArg star (h.symm i j),fun a b => ?_⟩
  simp only [star_star]
  calc
    _ = ∑ i, star (t i b) * t i a := Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ = _ := by rw [h.col]; by_cases hab : a=b <;> simp [hab,Ne.symm]

lemma row (i j : I) : (∑ a, t i a * star (t j a)) = if i=j then 1 else 0 := by
  have hh := h.dual.col i j
  simp only [star_star] at hh
  simpa only [fun a => h.symm a i,fun a => h.symm a j] using hh

lemma inner (hv : Frame p v) (a b : I) :
    star (transform t v a) * transform t v b = if a=b then p else 0 := by
  rw [transform,transform,star_sum,Finset.sum_mul]
  have he (i : I) : star (t i a • v i) * (∑ j, t j b • v j) =
      (star (t i a)*t i b) • p := by
    rw [Finset.mul_sum,Fintype.sum_eq_single i]
    · rw [star_smul,smul_mul_assoc,mul_smul_comm,smul_smul,hv.init]
    · intro j hij
      rw [star_smul,smul_mul_assoc,mul_smul_comm,hv.cross i j (Ne.symm hij),smul_zero,smul_zero]
  simp only [he,← Finset.sum_smul,h.col]
  split <;> simp

lemma frame (hv : Frame p v) : Frame p (transform t v) := by
  refine ⟨hv.proj,fun i => ?_,fun i j he => ?_⟩
  · rw [h.inner hv,ite_eq_left rfl]
  · rw [h.inner hv,ite_eq_right he]

lemma ranges (v : I → A) :
    ∑ a, transform t v a * star (transform t v a) = ∑ i, v i * star (v i) := by
  have he (i j : I) :
      ∑ a, (t i a • v i) * star (t j a • v j) = if i=j then v i * star (v j) else 0 := by
    simp only [star_smul,smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm (star (t j _)),← Finset.sum_smul,h.row]
    split <;> simp
  simp only [transform,star_sum,Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp only [he,Fintype.sum_ite_eq]

end BasisChange
end
end EW
