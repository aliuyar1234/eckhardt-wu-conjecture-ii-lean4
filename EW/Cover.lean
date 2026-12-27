module

public import EW.Mesh

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW.Mesh
noncomputable section

lemma chord_bound_aux {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (hu : 0 ≤ z.im*w.im) (hl : z.im^2 ≤ w.im^2) :
    ‖z-w‖^2 ≤ 2 * |z.re-w.re| := by
  have hp : z.im ^ 2 ≤ z.im * w.im := by
    have hh := mul_le_mul_of_nonneg_left hl (sq_nonneg z.im)
    nlinarith [sq_nonneg (z.im ^ 2 - z.im * w.im)]
  have he : z.re * (z.re-w.re) ≤ |z.re-w.re| := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) ((Complex.abs_re_le_norm _).trans_eq hz)
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  nlinarith [unit_sq hz,unit_sq hw]

lemma chord_bound {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hu : 0 ≤ z.im*w.im) :
    ‖z-w‖^2 ≤ 2 * |z.re-w.re| := by
  rcases le_total (z.im^2) (w.im^2) with h|h
  · exact chord_bound_aux hz hw hu h
  · rw [norm_sub_rev,abs_sub_comm]
    exact chord_bound_aux hw hz (by rwa [mul_comm]) h

variable {n : ℕ} (hn : 0 < n)

include hn in
lemma sign_match {z : ℂ} {i : Idx n} (h : 0 < weight i z) : 0 ≤ z.im * (centre i).im := by
  have hs := (of_pos h).2.2
  unfold side at hs
  split at hs
  · rename_i he
    have hp : (point n i.2.1.val)^2 = 1 := by
      unfold point
      rcases he with he|he
      · simp [he]
      · rw [he,mul_div_cancel_right₀ _ (by positivity : (n:ℝ) ≠ 0)]
        norm_num
    simp [centre,hp]
  · dsimp only [centre]
    cases hb : i.2.2 <;> simp only [hb,Bool.false_eq_true,↓reduceIte] at hs ⊢
    · have h' : z.im < 0 := by simpa using hs
      exact mul_nonneg_of_nonpos_of_nonpos h'.le (neg_nonpos.mpr (Real.sqrt_nonneg _))
    · have h' : 0 < z.im := by simpa using hs
      exact mul_nonneg h'.le (Real.sqrt_nonneg _)

include hn in
lemma close {z : ℂ} (hz : ‖z‖ = 1) {i : Idx n} (h : 0 < weight i z)
    {δ : ℝ} (hd : 0 < δ) (hn' : 4 < (n:ℝ) * δ^2) : ‖centre i - z‖ ≤ δ := by
  have ha := (of_pos h).2.1
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have he : (n:ℝ)*(z.re-(centre i).re) = 2*(coord n z - i.2.1.val) := by
    dsimp only [centre,coord,point]
    field_simp
    ring
  have h1 : (n:ℝ) * |z.re-(centre i).re| < 2 := by
    have ha' := congrArg abs he
    rw [abs_mul,abs_of_pos hp,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at ha'
    linarith
  have hc := chord_bound hz (centre_unit hn i) (sign_match hn h)
  rw [norm_sub_rev]
  have h2 := mul_le_mul_of_nonneg_left hc hp.le
  have h3 : ‖z-centre i‖ ^ 2 ≤ δ^2 := le_of_mul_le_mul_left (by linarith) hp
  nlinarith

lemma cover (n : ℕ) {z : ℂ} (hz : ‖z‖ = 1) : ∃ i : Idx n, 0 < weight i z := by
  let t := coord n z
  have hb := abs_le.mp ((Complex.abs_re_le_norm z).trans_eq hz)
  have ht : 0 ≤ t := by
    unfold t coord
    exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by norm_num)
  have ht' : t ≤ n := by
    unfold t coord
    nlinarith [mul_le_mul_of_nonneg_left hb.2 (Nat.cast_nonneg (α := ℝ) n)]
  let j : Fin (n+1) := ⟨⌊t⌋₊,Nat.lt_succ_of_le (Nat.floor_le_of_le ht')⟩
  have hh : 0 < max (0:ℝ) (1 - |coord n z - j.val|) := by
    apply lt_max_of_lt_right
    change 0 < 1 - |t-⌊t⌋₊|
    rw [abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le ht))]
    linarith [Nat.lt_floor_add_one t]
  have hs : ∃ b, 0 < side n j.val b z := by
    by_cases he : j.val = 0 ∨ j.val = n
    · exact ⟨true,by simp only [side,he,↓reduceIte,zero_lt_one]⟩
    have hne : z.im ≠ 0 := by
      intro hi
      have hh' : z.re = 1 ∨ z.re = -1 := by
        have hsq := unit_sq hz
        rw [hi] at hsq
        exact eq_or_eq_neg_of_sq_eq_sq _ _ (by nlinarith)
      apply he
      rcases hh' with e|e
      · right
        have ht'' : t = (n:ℝ) := by unfold t coord; rw [e]; ring
        change ⌊t⌋₊ = n
        rw [ht'',Nat.floor_natCast]
      · left
        change ⌊t⌋₊ = 0
        simp [t,coord,e]
    rcases lt_or_gt_of_ne hne with h|h
    · exact ⟨false,by simp only [side,he,Bool.false_eq_true,↓reduceIte]; simpa using h⟩
    · exact ⟨true,by simp only [side,he,↓reduceIte]; simpa using h⟩
  obtain ⟨b,hb'⟩ := hs
  exact ⟨(⟨j.val % 2, Nat.mod_lt _ (by decide)⟩,j,b),by
    simp only [weight,↓reduceIte]; exact mul_pos hh hb'⟩

end
end EW.Mesh
