module

public import EW.SpectrumHats

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section
open scoped CStarAlgebra ComplexOrder

variable {A B : Type*} [CStarAlgebra A]
  [CStarAlgebra B]

open Mesh
variable {V : A} (hv : V ∈ unitary A) {n : ℕ} (σ : B →⋆ₐ[ℂ] A)

def interpolate (n : ℕ) : (Fin 2 → Cell n → B) →ₗ[ℂ] A where
  toFun x := ∑ i : Idx n, σ (x i.1 i.2) * H hv i
  map_add' x y := by simp only [Pi.add_apply, map_add,add_mul,Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply,map_smul,smul_mul_assoc,← Finset.smul_sum,RingHom.id_apply]

lemma interpolate_apply (x : Fin 2 → Cell n → B) :
    interpolate hv σ n x = ∑ i : Idx n, σ (x i.1 i.2) * H hv i := rfl

lemma interpolate_const (n : ℕ) (b : B) :
    interpolate hv σ n (fun _ _ => b) = σ b := by
  rw [interpolate_apply,← Finset.mul_sum,H_sum,mul_one]

lemma interpolate_one (n : ℕ) : interpolate hv σ n 1 = 1 :=
  (interpolate_const hv σ n 1).trans (map_one σ)

lemma interpolate_single (c : Fin 2) (x : Cell n → B) :
    interpolate hv σ n (Pi.single c x) = ∑ i : Cell n, σ (x i) * H hv (c,i) := by
  rw [interpolate_apply,Fintype.sum_prod_type,Fintype.sum_eq_single c]
  · simp
  intro b hb
  simp [Pi.single_eq_of_ne hb]

variable (hc : ∀ b, Commute (σ b) V)

include hc in
lemma commute_H (i : Idx n) (b : B) : Commute (σ b) (H hv i) := by
  have hh (b : B) : Commute (star (σ b)) V := by rw [← map_star]; exact hc _
  exact ((hc b).symm.cfcHom (isStarNormal_of_mem_unitary hv) (hh b).star_right.symm (hat hv i)).symm

include hc in
lemma interpolate_zero (c : Fin 2) (x y : Cell n → B) (hxy : x*y = 0) :
    interpolate hv σ n (Pi.single c x) * interpolate hv σ n (Pi.single c y) = 0 := by
  rw [interpolate_single,interpolate_single,Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [mul_assoc,← mul_assoc (H hv (c,i)),← (commute_H hv σ hc (c,i) (y j)).eq,mul_assoc (σ (y j))]
  by_cases he : i = j
  · subst j
    have hh : x i*y i = 0 := congrFun hxy i
    rw [← mul_assoc,← map_mul σ,hh,map_zero,zero_mul]
  · rw [H_disjoint hv c he,mul_zero,mul_zero]

include hc in
lemma interpolate_gram [PartialOrder A] [StarOrderedRing A] (n : ℕ) :
    Gram (interpolate hv σ n) := by
  intro m a b
  simp only [interpolate_apply, Finset.mul_sum,Finset.sum_mul,Pi.mul_apply,Pi.star_apply]
  conv_rhs =>
    enter [2,i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_nonneg
  intro k _
  obtain ⟨r,hr,hcr⟩ := H_shape hv k
  let w (i : Fin m) := σ (a i k.1 k.2) * r
  have he (i j : Fin m) :
      σ (star (a i k.1 k.2) * a j k.1 k.2) * H hv k = star (w i) * w j := by
    let x := star (a i k.1 k.2) * a j k.1 k.2
    have hs : Commute (σ x) (star r) := by
      apply Commute.star_right
      exact hcr _ (by rw [← map_star]; exact hc _) (by rw [star_star]; exact hc _)
    change σ x * H hv k = _
    rw [hr,← mul_assoc,hs.eq]
    simp only [x,w,map_mul,map_star,star_mul,mul_assoc]
  simp only [he,square_expand]
  exact star_mul_self_nonneg _

end
end EW
