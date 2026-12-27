module

public import EW.Diagonal

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section

variable {N : Type} [Group N] {A : Type*} [CStarAlgebra A]

namespace Assembly
open Fourier
variable {s : System N A} {E : Subgroup N} {γ : Aut A} {k : ℕ} {p q : A} {P v : Fin k → A}

def rest (P v : Fin k → A) (i : Fin k) := P i - v i*star (v i)
def bands (v : Fin k → A) (i : Fin k) := ft v i * star (ft v i)
def shiftPhase (v : Fin k → A) := diagonal (bands v) adjust
def expanded (q : A) (v : Fin k → A) : Fin (k+1) → A := Fin.cons q (ft v)
def out (q : A) (v : Fin k → A) := ift (expanded q v)

variable (h : Assembly s E γ k p q P v)
include h

lemma frame : Frame q v := by
  refine ⟨h.proj,fun i => (h.init i).init,?_⟩
  intro i j he
  exact col_orth (h.orth.proj i) (h.orth.zero i j he) (h.support i) (h.support j)

lemma off (i : Fin k) : q*v i = 0 :=
  zero_mul_meet ((h.orth.proj i).orth_rev h.proj (h.rem i)) h.proj.idem (h.support i)

lemma ft_frame : Frame q (ft v) := (basis _).frame h.frame

lemma ft_off (i : Fin k) : q*ft v i = 0 := transform_kill h.off _ i

lemma expanded_frame : Frame q (expanded q v) := plus_frame h.ft_frame h.ft_off

lemma out_frame : Frame q (out q v) := (basis _).dual.frame h.expanded_frame

lemma out_total : ∑ i, out q v i*star (out q v i) = q + ∑ j, v j*star (v j) := by
  rw [out,ift,(basis _).dual.ranges,expanded,plus_ranges h.ft_frame,ft,(basis _).ranges]

lemma band_orth : Orth (bands v) := h.ft_frame.ranges

lemma phase_unitary : shiftPhase v ∈ unitary A := diagonal_unit h.band_orth adjust_unit

lemma phase_near : ‖shiftPhase v-1‖ ≤ 2*(Real.pi/k) :=
  diagonal_near h.band_orth (by positivity) adjust_near

lemma phase_center : Central s E (shiftPhase v) := by
  have hc (i : Fin k) : Central s E (ft v i) := transform_central h.v_c _ _
  exact diagonal_center (fun i => (hc i).mul (hc i).adj) _

lemma phase_on (j : Fin k) : Ad h.phase_unitary (ft v j) = adjust j • ft v j :=
  h.ft_frame.diagonal_ad h.ft_off adjust_unit _

lemma phase_fixed : Ad h.phase_unitary q = q := by
  apply ad_fix
  apply diagonal_off h.band_orth _ h.proj
  intro i
  rw [bands,← mul_assoc,h.ft_off,zero_mul]

lemma on_spectrum (i : Fin (k+1)) :
    (Ad h.phase_unitary * γ) (expanded q v i) = star (freq i) • expanded q v i := by
  cases i using Fin.cases with
  | zero =>
    rw [expanded,Fin.cons_zero,StarAlgEquiv.mul_apply,h.fixed,h.phase_fixed,freq_zero,star_one,one_smul]
  | succ i =>
    rw [expanded,Fin.cons_succ,StarAlgEquiv.mul_apply,Fourier.forward h.shift,map_smul,h.phase_on,
      smul_smul,adjust_mul]

lemma out_shift (i : Fin (k+1)) : (Ad h.phase_unitary * γ) (out q v i) =
    out q v (finRotate (k+1) i) := Fourier.inverse h.on_spectrum i

lemma expanded_in (i : Fin (k+1)) : expanded q v i ∈ s.C := by
  cases i using Fin.cases with
  | zero => exact h.q_in
  | succ i => exact transform_mem h.v_in _ _

lemma expanded_central (i : Fin (k+1)) : Central s E (expanded q v i) := by
  cases i using Fin.cases with
  | zero => exact h.q_c
  | succ i => exact transform_central h.v_c _ _

lemma out_in (i : Fin (k+1)) : out q v i ∈ s.C := transform_mem h.expanded_in (fun i j => star (Fourier.coeff i j)) i
lemma out_central (i : Fin (k+1)) : Central s E (out q v i) := transform_central h.expanded_central (fun i j => star (Fourier.coeff i j)) i

end Assembly
end
end EW
