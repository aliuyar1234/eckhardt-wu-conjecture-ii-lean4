module

public import EW.Spectrum

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section

variable {N : Type} [Group N] {A : Type*} [CStarAlgebra A]

structure DoubleCycle (s : System N A) (E : Subgroup N) (γ : Aut A) (k : ℕ)
    (p : A) (r : Rungs k → A) : Prop where
  orth : Orth r
  inside : ∀ i, r i ∈ s.C
  central : ∀ i, Central s E (r i)
  total : ∑ i, r i = p
  shift : ∀ i, γ (r i) = r (advance k i)

namespace Assembly
open Fourier
variable {s : System N A} {E : Subgroup N} {γ : Aut A} {k : ℕ} {p q : A} {P v : Fin k → A}

def rungs (P v : Fin k → A) (q : A) : Rungs k → A :=
  Sum.elim (rest P v) (fun i => out q v i*star (out q v i))

variable (h : Assembly s E γ k p q P v)
include h

lemma rest_proj (i : Fin k) : IsStarProjection (rest P v i) :=
  (h.orth.proj i).diff (h.init i).fin (by rw [← mul_assoc,h.support])

lemma rest_sub (i : Fin k) : P i * rest P v i = rest P v i := by
  rw [rest,mul_sub,(h.orth.proj i).idem,← mul_assoc,h.support]

lemma rest_le (i : Fin k) : rest P v i * P i = rest P v i :=
  (h.orth.proj i).sub_rev (h.rest_proj i) (h.rest_sub i)

lemma rest_orth : Orth (rest P v) :=
  ⟨h.rest_proj,fun i j he => zero_mul_meet (h.orth.zero i j he) (h.rest_le i) (h.rest_sub j)⟩

lemma rest_off (i j : Fin k) : rest P v i * v j = 0 := by
  by_cases he : i = j
  · subst j
    rw [rest,sub_mul,h.support,(h.init i).range_eq,sub_self]
  · exact zero_mul_meet (h.orth.zero i j he) (h.rest_le i) (h.support j)

lemma rest_ft (i j : Fin k) : rest P v i * ft v j = 0 := transform_kill (h.rest_off i) _ _

lemma rest_fixed (i : Fin k) : Ad h.phase_unitary (rest P v i) = rest P v i := by
  apply ad_fix
  apply diagonal_off h.band_orth _ (h.rest_proj i)
  intro j
  rw [bands,← mul_assoc,h.rest_ft,zero_mul]

lemma rest_expanded (i : Fin k) (j : Fin (k+1)) : rest P v i * expanded q v j = 0 := by
  cases j using Fin.cases with
  | zero => exact zero_mul_meet (h.rem i) (h.rest_le i) h.proj.idem
  | succ j => exact h.rest_ft i j

lemma cross (i : Fin k) (j : Fin (k+1)) : rest P v i * (out q v j * star (out q v j)) = 0 := by
  have hh : rest P v i * out q v j = 0 :=
    transform_kill (h.rest_expanded i) (fun i j => star (Fourier.coeff i j)) _
  rw [← mul_assoc,hh,zero_mul]

lemma rungs_orth : Orth (rungs P v q) := by
  constructor
  · rintro (i|i)
    · exact h.rest_proj i
    · exact h.out_frame.ranges.proj i
  · rintro (i|i) (j|j) he
    · exact h.rest_orth.zero _ _ (fun hij => he (congrArg Sum.inl hij))
    · exact h.cross i j
    · exact (h.rest_proj j).orth_rev (h.out_frame.ranges.proj i) (h.cross j i)
    · exact h.out_frame.ranges.zero _ _ (fun hij => he (congrArg Sum.inr hij))

lemma double : DoubleCycle s E (Ad h.phase_unitary*γ) k p (rungs P v q) := by
  refine ⟨h.rungs_orth,?_,?_,?_,?_⟩
  · rintro (i|i)
    · exact s.C.sub_mem (h.p_in i) (s.C.mul_mem (h.v_in i) (s.C.star_mem' (h.v_in i)))
    · exact s.C.mul_mem (h.out_in i) (s.C.star_mem' (h.out_in i))
  · rintro (i|i)
    · exact (h.p_c i).sub ((h.v_c i).mul (h.v_c i).adj)
    · exact (h.out_central i).mul (h.out_central i).adj
  · rw [Fintype.sum_sum_type]
    change (∑ i, rest P v i) + (∑ j, out q v j * star (out q v j)) = p
    rw [h.out_total]
    unfold rest
    rw [Finset.sum_sub_distrib,← h.cover]
    abel
  · rintro (i|i)
    · change Ad h.phase_unitary (γ (rest P v i)) = rest P v (finRotate k i)
      have hh : γ (rest P v i) = rest P v (finRotate k i) := by
        rw [rest,rest,map_sub,map_mul,map_star,h.cycle,h.shift]
      rw [hh,h.rest_fixed]
    · change (Ad h.phase_unitary * γ) (out q v i * star (out q v i)) =
        out q v (finRotate (k+1) i) * star (out q v (finRotate (k+1) i))
      rw [map_mul,map_star,h.out_shift]

end Assembly
end
end EW
