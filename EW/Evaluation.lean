module

public import EW.Geometric

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section
open scoped CStarAlgebra ComplexOrder

variable {A B : Type*} [CStarAlgebra A]
  [CStarAlgebra B]

variable {τ : A →ₗ[ℂ] ℂ} {σ : B →⋆ₐ[ℂ] A} {E : A →ₗ[ℂ] B}
    (ht : Tracial τ) (hf : FaithfulOn τ σ)
    (he : ∀ b x, τ (σ b * σ (E x)) = τ (σ b * x))

include hf he in
lemma expect_left (b : B) (x : A) : E (σ b*x) = b * E x := by
  apply expect_eq hf he
  intro c
  rw [map_mul σ,← mul_assoc,← mul_assoc,← map_mul σ,he]

include hf he in
lemma expect_zero {x : A} (h : ∀ b : B, τ (σ b*x) = 0) : E x = 0 := by
  apply expect_eq hf he
  intro b
  rw [h,map_zero,mul_zero,map_zero]

def sample (E : A →ₗ[ℂ] B) (V : A) (z : ℂ) (n : ℕ) : A →ₗ[ℂ] B :=
  compress E (geo (star z • V) (n+1)) ((n:ℝ)+1)⁻¹

def fejer (n : ℕ) : ℂ := ((n:ℂ)+1)⁻¹ * n

variable {V : A} (hv : V ∈ unitary A) (hc : ∀ b, Commute (σ b) V)
    (hp : ∀ (b : B) (n : ℕ), τ (σ b * V^(n+1)) = 0)
    {z : ℂ} (hz : ‖z‖ = 1)

include hp hf he in
lemma expect_powers (w : ℂ) (n : ℕ) : E ((w • V)^(n+1)) = 0 := by
  rw [smul_pow,map_smul,expect_zero hf he (fun b => hp b n),smul_zero]

include he ht hf hp hv hz in
lemma sample_one (n : ℕ) : sample E V z n 1 = 1 := by
  have huv := phase_mul (show star z ∈ unitary ℂ from phase_unit ((norm_star z).trans hz)) hv
  have hu : E 1 = 1 := by rw [← map_one σ,expect_fix hf he]
  rw [sample,compress_apply,mul_one,geo_norm huv (expect_powers hf he hp _) hu
    (expect_star ht hf he),smul_smul]
  push_cast
  rw [inv_mul_cancel₀ (by exact_mod_cast (show (n:ℝ)+1 ≠ 0 by positivity)),one_smul]

include he ht hf hp hv hz hc in
lemma sample_fix (n : ℕ) (b : B) : sample E V z n (σ b) = b := by
  let c := geo (star z • V) (n+1)
  have hc' : Commute (σ b) (star c) := by
    apply Commute.star_right
    rw [← map_star]
    exact geo_commutes ((hc _).smul_right _) _
  have hu := sample_one ht hf he hv hp hz n
  rw [sample,compress_apply,mul_one] at hu
  rw [sample,compress_apply,← hc'.eq,mul_assoc,expect_left hf he,← mul_smul_comm]
  dsimp only [c]
  rw [hu,mul_one]

include he ht hf hp hv hz in
lemma sample_value (n : ℕ) : sample E V z n V = (fejer n * z) • (1:B) := by
  have huv := phase_mul (show star z ∈ unitary ℂ from phase_unit ((norm_star z).trans hz)) hv
  have hu : E 1 = 1 := by rw [← map_one σ,expect_fix hf he]
  have hv' : V = z • star z • V := by
    rw [smul_smul,show z * star z = 1 from (phase_unit hz).2,one_smul]
  calc
    sample E V z n V = sample E V z n (z • star z • V) := congrArg _ hv'
    _ = _ := by
      rw [map_smul,sample,compress_apply,geo_shift huv (expect_powers hf he hp _) hu
        (expect_star ht hf he),smul_smul,smul_smul,fejer]
      push_cast
      congr 1
      ring

lemma sample_gram [PartialOrder B] [StarOrderedRing B] (h : Gram E)
    (V : A) (z : ℂ) (n : ℕ) : Gram (sample E V z n) :=
  compress_gram h _ (by positivity)

end
end EW
