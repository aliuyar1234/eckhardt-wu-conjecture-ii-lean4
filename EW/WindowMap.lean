module

public import EW.MatrixEntry

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section

open scoped ComplexOrder CStarAlgebra InnerProductSpace Classical

variable {G : Type} [Group G]

variable {A : Type*} [CStarAlgebra A] {I : Type} [Fintype I] (V : G →* A) {f : I → G}

def normalizedWindow (f : I → G) : reduced G →ₗ[ℂ] A :=
  (Fintype.card I : ℝ)⁻¹ • windowMap V f

lemma normalizedWindow_gram [PartialOrder A] [StarOrderedRing A] (f : I → G) :
    Gram (normalizedWindow V f) := by
  intro n a b
  simp only [normalizedWindow,LinearMap.smul_apply,mul_smul_comm,smul_mul_assoc,← Finset.smul_sum]
  exact smul_nonneg (by positivity) (windowMap_gram V f _ a b)

variable (hv : ∀ g, V g ∈ unitary A) (hf : Function.Injective f)
include hv hf

lemma window_eval (g : G) : windowMap V f (left G g) =
    ∑ j, if g * f j ∈ Set.range f then V g else 0 := by
  rw [windowMap_apply,left_coe,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [entry_apply,reg_entry]
  by_cases he : g*f j ∈ Set.range f
  · rw [ite_eq_left he]
    obtain ⟨i,hi⟩ := he
    rw [Fintype.sum_eq_single i]
    · rw [ite_eq_left hi,one_smul,hi,map_mul,mul_assoc,Unitary.mul_star_self_of_mem (hv _),mul_one]
    · intro k hk
      rw [ite_eq_right (fun h => hk (hf (h.trans hi.symm))),zero_smul]
  · rw [ite_eq_right he]
    exact Finset.sum_eq_zero fun i _ => by rw [ite_eq_right (fun e => he ⟨i,e⟩),zero_smul]

lemma normalizedWindow_one [Nonempty I] : normalizedWindow V f 1 = 1 := by
  rw [normalizedWindow,LinearMap.smul_apply,← map_one (left G),window_eval V hv hf]
  simp only [one_mul,Set.mem_range_self,ite_true,map_one,Finset.sum_const,Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ (by positivity : (Fintype.card I : ℝ) ≠ 0)]

omit hv hf in
lemma boundary_sum {K : Type} [Fintype K] {n : ℕ} (a : A) :
    (∑ i : Fin (n+1) × K, if i.1.val < n then a else 0) = (n:ℝ) • (Fintype.card K:ℝ) • a := by
  rw [Fintype.sum_prod_type,Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc,Fin.isLt,ite_true,Fin.val_last,lt_self_iff_false,ite_false,
    Finset.sum_const_zero,add_zero,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    Nat.cast_smul_eq_nsmul]

omit hf in
lemma window_shift {K : Type} [Fintype K] [Nonempty K] {n : ℕ} {u : Fin (n+1) × K → G}
    (hu : Function.Injective u) {g : G} (h : ∀ i, g * u i ∈ Set.range u ↔ i.1.val < n) :
    normalizedWindow V u (left G g) = (1-1/((n:ℝ)+1)) • V g := by
  rw [normalizedWindow,LinearMap.smul_apply,window_eval V hv hu]
  simp only [h,boundary_sum,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_add,
    Nat.cast_one,smul_smul]
  congr 1
  have hc : (Fintype.card K : ℝ) ≠ 0 := by positivity
  field_simp
  ring

end
end EW
