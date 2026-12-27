module

public import EW.Cover

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW.Mesh
noncomputable section

def total (n : ℕ) (z : ℂ) := ∑ i : Idx n, weight i z
def part {n : ℕ} (i : Idx n) (z : ℂ) := weight i z / total n z

lemma total_pos (n : ℕ) {z : ℂ} (hz : ‖z‖ = 1) : 0 < total n z := by
  obtain ⟨i,hi⟩ := cover n hz
  exact Finset.sum_pos' (fun j _ => weight_nonneg j z) ⟨i,Finset.mem_univ _,hi⟩

lemma total_cont (n : ℕ) : Continuous (total n) := continuous_finsetSum _ (fun i _ => weight_cont i)

variable {n : ℕ}

lemma part_cont (i : Idx n) {s : Set ℂ} (hs : ∀ z ∈ s, ‖z‖ = 1) :
    ContinuousOn (part i) s :=
  (weight_cont i).continuousOn.div (total_cont n).continuousOn
    (fun z hz => (total_pos n (hs z hz)).ne')

lemma part_nn (i : Idx n) {z : ℂ} (hz : ‖z‖ = 1) : 0 ≤ part i z :=
  div_nonneg (weight_nonneg _ _) (total_pos _ hz).le

lemma part_sum (n : ℕ) {z : ℂ} (hz : ‖z‖ = 1) : ∑ i : Idx n, part i z = 1 := by
  simp only [part,← Finset.sum_div]
  exact div_self (total_pos n hz).ne'

lemma part_disjoint (c : Fin 2) {i j : Cell n} (hij : i ≠ j) (z : ℂ) :
    part (c,i) z * part (c,j) z = 0 := by
  rw [part,part,div_mul_div_comm,disjoint c hij,zero_div]

lemma part_error (hn : 0 < n) {δ : ℝ} (hd : 0 < δ) (hn' : 4 < (n:ℝ) * δ^2)
    {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(∑ i : Idx n, centre i * (part i z:ℂ)) - z‖ ≤ δ := by
  have he : ∑ i : Idx n, (part i z:ℂ) = 1 := by
    rw [← Complex.ofReal_sum,part_sum n hz, Complex.ofReal_one]
  calc
    _ = ‖∑ i : Idx n, (centre i - z) * (part i z:ℂ)‖ := by
      simp only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,he,mul_one]
    _ ≤ ∑ i : Idx n, ‖(centre i - z) * (part i z:ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ i : Idx n, δ * part i z := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul,Complex.norm_of_nonneg (part_nn i hz)]
      rcases (weight_nonneg i z).eq_or_lt with h|h
      · simp [part,← h]
      exact mul_le_mul_of_nonneg_right (close hn hz h hd hn') (part_nn i hz)
    _ = δ := by rw [← Finset.mul_sum,part_sum n hz,mul_one]

end
end EW.Mesh
