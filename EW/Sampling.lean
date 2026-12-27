module

public import EW.Interpolation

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

def collect (E : A →ₗ[ℂ] B) (V : A) (n m : ℕ) : A →ₗ[ℂ] (Fin 2 → Cell n → B) :=
  LinearMap.pi (fun i => LinearMap.pi (fun j => sample E V (centre (i,j)) m))

lemma collect_apply (E : A →ₗ[ℂ] B) (x : A) (i : Fin 2) (j : Cell n) (m : ℕ) :
    collect E V n m x i j = sample E V (centre (i,j)) m x := rfl

lemma collect_gram [PartialOrder B] [StarOrderedRing B] {E : A →ₗ[ℂ] B} (h : Gram E)
    (V : A) (n m : ℕ) : Gram (collect E V n m) := by
  intro l a b c i
  simp only [Finset.sum_apply,Pi.mul_apply,Pi.star_apply,collect_apply,Pi.zero_apply]
  exact sample_gram h V (centre (c,i)) m l a (fun k => b k c i)

variable {τ : A →ₗ[ℂ] ℂ} {E : A →ₗ[ℂ] B}
    (ht : Tracial τ) (hf : FaithfulOn τ σ)
    (he : ∀ b x, τ (σ b * σ (E x)) = τ (σ b * x))
    (hc : ∀ b, Commute (σ b) V) (hp : ∀ (b : B) (l : ℕ), τ (σ b * V^(l+1)) = 0)

include hc hf he in
lemma sample_left (b : B) (x : A) (z : ℂ) (m : ℕ) :
    sample E V z m (σ b*x) = b * sample E V z m x := by
  have hc' : Commute (σ b) (star (geo (star z • V) (m+1))) := by
    apply Commute.star_right
    rw [← map_star]
    exact geo_commutes ((hc _).smul_right _) _
  rw [sample,compress_apply,← mul_assoc,← hc'.eq,mul_assoc,mul_assoc,expect_left hf he,
    compress_apply,mul_smul_comm]
  simp only [mul_assoc]

include ht hf he hv hp in
lemma collect_one (hn : 0 < n) (m : ℕ) : collect E V n m 1 = 1 := by
  funext i j
  exact sample_one ht hf he hv hp (centre_unit hn (i,j)) m

include ht hf he hv hp hc in
lemma composite_fix (hn : 0 < n) (m : ℕ) (b : B) :
    interpolate hv σ n (collect E V n m (σ b)) = σ b := by
  have heq : collect E V n m (σ b) = fun _ _ => b := by
    funext i j
    exact sample_fix ht hf he hv hc hp (centre_unit hn (i,j)) m b
  rw [heq,interpolate_const]

include ht hf he hv hp hc in
lemma composite_value (hn : 0 < n) (m : ℕ) (b : B) :
    interpolate hv σ n (collect E V n m (σ b*V)) =
      σ b * (fejer m • (∑ i : Idx n, centre i • H hv i)) := by
  rw [interpolate_apply,Finset.smul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [collect_apply,sample_left σ hf he hc,sample_value ht hf he hv hp (centre_unit hn _)]
  rw [map_mul σ,map_smul,map_one]
  rw [mul_assoc,smul_mul_assoc,one_mul,smul_smul]
open Filter Topology
lemma fejer_tendsto : Tendsto fejer atTop (𝓝 1) := by
  have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).ofReal
  have ht' := (tendsto_const_nhds (x := (1:ℂ))).sub ht
  simp only [Complex.ofReal_zero,sub_zero] at ht'
  refine ht'.congr' (Eventually.of_forall fun m => ?_)
  dsimp only [fejer]
  push_cast
  have h : (m:ℂ)+1 ≠ 0 := by exact_mod_cast (show (m:ℝ)+1 ≠ 0 by positivity)
  field_simp
  ring

end
end EW
