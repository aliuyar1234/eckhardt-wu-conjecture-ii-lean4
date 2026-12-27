module

public import EW.CorrectionUnit

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section

variable {N : Type} [Group N] {A : Type*} [CStarAlgebra A]

variable {s : System N A} {E F : Subgroup N} {γ : Aut A} {k j : ℕ}
    {p q v : A} {R : ℕ → A}

lemma choose_count {δ : ℝ} (hd : 0 < δ) :
    ∃ j : ℕ, 0 < j ∧ (Real.sqrt j)⁻¹ * 2 ≤ δ := by
  obtain ⟨j,hj⟩ := exists_nat_gt ((2/δ)^2)
  have hj' : 0 < (j:ℝ) := (sq_nonneg _).trans_lt hj
  refine ⟨j,by exact_mod_cast hj',?_⟩
  have he : 2 / δ ≤ Real.sqrt j := Real.le_sqrt_of_sq_le hj.le
  exact (inv_mul_le_iff₀ (by positivity : 0 < Real.sqrt j)).mpr ((div_le_iff₀ hd).mp he)

lemma choose_height {δ : ℝ} (hd : 0 < δ) :
    ∃ k : ℕ, 0 < k ∧ 2 * (Real.pi / k) ≤ δ := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2*Real.pi/δ)
  have hk' : 0 < (k:ℝ) := lt_trans (by positivity) hk
  refine ⟨k,by exact_mod_cast hk',?_⟩
  rw [← mul_div_assoc,div_le_iff₀ hk',mul_comm δ]
  exact ((div_lt_iff₀ hd).mp hk).le

lemma Split.place (h : Split s E γ (j*k) p q R) (hk : 0 < k) (hj : 0 < j)
    (hs : s.Stable γ) (hb : Backwards s E F γ (j*k))
    (hv : Initial q v) (hr : R 0*v=v) (hi : v ∈ s.C) (hc : Central s F v)
    {δ ε : ℝ} (ha : CanAlign A δ ε) (hn : (Real.sqrt j)⁻¹ * 2 ≤ δ) :
    ∃ (w : A) (hw : w ∈ unitary A) (P u : Fin k → A),
      ‖w-1‖ ≤ ε ∧ Central s E w ∧ Assembly s E (Ad hw*γ) k p q P u := by
  obtain ⟨hx,hx'⟩ := stack_init h hk hj hv hr
  obtain ⟨w,hw,h1,h2,h3⟩ := h.group.adjusted hk hx hx'
    (fun _ he => stack_comm hb hc he) (fun i _ => hs.iterate i _ (stack_in hs hi k j)) ha
    ((stack_close γ k j hv).trans hn)
  exact ⟨w,hw,_,_,h1,h2,h3⟩

end
end EW
