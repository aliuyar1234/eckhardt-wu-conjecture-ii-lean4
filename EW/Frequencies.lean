module

public import EW.Fourier

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW.Fourier
noncomputable section
open Real Complex
variable {k : ℕ}

def adjust (j : Fin k) := star (freq j.succ) * freq j

lemma adjust_unit (j : Fin k) : adjust j ∈ unitary ℂ :=
  (unitary ℂ).mul_mem (Unitary.star_mem (freq_unit _)) (freq_unit _)

lemma adjust_mul (j : Fin k) : star (freq j) * adjust j = star (freq j.succ) := by
  rw [adjust,mul_left_comm,Unitary.star_mul_self_of_mem (freq_unit _),mul_one]

lemma adjust_near (j : Fin k) : ‖adjust j - 1‖ ≤ 2*(π/k) := by
  have he : adjust j - 1 = star (freq j.succ) * (freq j - freq j.succ) := by
    rw [mul_sub,Unitary.star_mul_self_of_mem (freq_unit _),adjust]
  rw [he,norm_mul,norm_star,CStarRing.norm_of_mem_unitary (freq_unit _),one_mul,norm_sub_rev]
  exact freq_near _

variable {A : Type*} [CStarAlgebra A] {γ : Aut A} {v : Fin k → A}

def ft (v : Fin k → A) := transform coeff v
def ift (v : Fin k → A) := transform (fun i j => star (coeff i j)) v

lemma forward (h : ∀ i, γ (v i) = v (finRotate k i)) (j : Fin k) :
    γ (ft v j) = star (freq j) • ft v j := by
  unfold ft transform
  rw [map_sum,Finset.smul_sum]
  apply Fintype.sum_equiv (finRotate k)
  intro i
  rw [map_smul,h,coeff_next,smul_smul,mul_left_comm,
    Unitary.star_mul_self_of_mem (freq_unit _),mul_one]

lemma inverse (h : ∀ i, γ (v i) = star (freq i) • v i) (j : Fin k) :
    γ (ift v j) = ift v (finRotate k j) := by
  unfold ift transform
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  rw [map_smul,h,smul_smul,coeff_symm i (finRotate k j),coeff_next,coeff_symm j i,star_mul,
    mul_comm (star (freq i))]

lemma plus_frame {q : A} (h : Frame q v) (hz : ∀ i, q*v i = 0) :
    Frame q (Fin.cons q v : Fin (k+1) → A) := by
  constructor
  · exact h.proj
  · intro i
    cases i using Fin.cases with
    | zero => rw [Fin.cons_zero,h.proj.star_eq,h.proj.idem]
    | succ i => rw [Fin.cons_succ,h.init]
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact fun he => (he rfl).elim
    · intro _
      rw [Fin.cons_zero,Fin.cons_succ,h.proj.star_eq,hz]
    · rename_i i
      intro _
      rw [Fin.cons_zero,Fin.cons_succ]
      simpa only [star_mul,h.proj.star_eq,star_zero] using congrArg star (hz i)
    · rename_i i j
      intro he
      rw [Fin.cons_succ,Fin.cons_succ]
      exact h.cross i j (fun h => he (congrArg Fin.succ h))

lemma plus_ranges {q : A} (h : Frame q v) :
    (∑ i, (Fin.cons q v : Fin (k+1) → A) i * star ((Fin.cons q v : Fin (k+1) → A) i)) =
    q + ∑ j, v j * star (v j) := by
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,h.proj.star_eq,h.proj.idem]

end
end EW.Fourier
