module

public import EW.Hats
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unitary
public import Mathlib.Analysis.CStarAlgebra.Spectrum

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW.Mesh
noncomputable section

variable {A : Type*} [CStarAlgebra A] {V : A} (hv : V ∈ unitary A) {n : ℕ}

def root (hv : V ∈ unitary A) (i : Idx n) : C(spectrum ℂ V, ℂ) :=
  ⟨fun z => (Real.sqrt (part i z.val) : ℂ), Complex.continuous_ofReal.comp
    (part_cont (s := spectrum ℂ V) i (fun _ hz => spectrum.norm_eq_one_of_unitary hv hz)).sqrt.domRestrict⟩

def hat (hv : V ∈ unitary A) (i : Idx n) : C(spectrum ℂ V, ℂ) := star (root hv i) * root hv i

lemma hat_apply (i : Idx n) (z : spectrum ℂ V) : hat hv i z = (part i z.val : ℂ) := by
  change star (Real.sqrt (part i z.val):ℂ) * (Real.sqrt (part i z.val):ℂ) = _
  rw [Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,← sq,
    Real.sq_sqrt (part_nn i (spectrum.norm_eq_one_of_unitary hv z.property))]

def H (hv : V ∈ unitary A) (i : Idx n) : A := cfcHom (isStarNormal_of_mem_unitary hv) (hat hv i)

lemma H_sum (n : ℕ) : ∑ i : Idx n, H hv i = 1 := by
  have he : ∑ i : Idx n, hat hv i = 1 := by
    apply ContinuousMap.ext
    intro z
    rw [sum_apply]
    simp only [hat_apply,← Complex.ofReal_sum,
      part_sum n (spectrum.norm_eq_one_of_unitary hv z.property),Complex.ofReal_one]
    rfl
  rw [show (fun i : Idx n => H hv i) = (fun i => cfcHom (isStarNormal_of_mem_unitary hv)
      (hat hv i)) from rfl,← map_sum,he,map_one]

lemma H_shape (i : Idx n) :
    ∃ b : A, H hv i = star b * b ∧ ∀ x : A, Commute x V → Commute (star x) V → Commute x b := by
  let h := isStarNormal_of_mem_unitary hv
  refine ⟨cfcHom h (root hv i),by rw [H,hat,map_mul,map_star],?_⟩
  intro x hx hx'
  exact (hx.symm.cfcHom h (hx'.star_right.symm) _).symm

lemma H_disjoint (c : Fin 2) {i j : Cell n} (hij : i ≠ j) : H hv (c,i) * H hv (c,j) = 0 := by
  have he : hat hv (c,i) * hat hv (c,j) = 0 := by
    apply ContinuousMap.ext
    intro z
    rw [mul_apply,hat_apply,hat_apply,← Complex.ofReal_mul,
      part_disjoint c hij,Complex.ofReal_zero]
    rfl
  rw [H,H,← map_mul,he,map_zero]

lemma H_error (hn : 0 < n) {δ : ℝ} (hd : 0 < δ) (hn' : 4 < (n:ℝ) * δ^2) :
    ‖(∑ i : Idx n, centre i • H hv i) - V‖ ≤ δ := by
  have h := isStarNormal_of_mem_unitary hv
  let Z := ContinuousMap.restrict (spectrum ℂ V) (ContinuousMap.id ℂ)
  let f := (∑ i : Idx n, centre i • hat hv i) - Z
  have he : (∑ i : Idx n, centre i • H hv i) - V = cfcHom h f := by
    simp only [f,Z,map_sub,map_sum,map_smul,cfcHom_id,H]
  rw [he,norm_cfcHom V f h]
  apply (ContinuousMap.norm_le _ hd.le).mpr
  intro z
  simp only [f,Z,sub_apply,sum_apply,smul_apply,
    hat_apply,ContinuousMap.restrict_apply,ContinuousMap.id_apply,smul_eq_mul]
  exact part_error hn hd hn' (spectrum.norm_eq_one_of_unitary hv z.property)

end
end EW.Mesh
