module

public import EW.Evaluation

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW.Mesh
noncomputable section

abbrev Cell (n : ℕ) := Fin (n+1) × Bool
abbrev Idx (n : ℕ) := Fin 2 × Cell n
variable {n : ℕ} (hn : 0 < n)

def coord (n : ℕ) (z : ℂ) : ℝ := n * (z.re + 1) / 2
def point (n j : ℕ) : ℝ := 2 * (j:ℝ) / n - 1
def centre (i : Idx n) : ℂ :=
  let x := point n i.2.1.val
  ⟨x,if i.2.2 then Real.sqrt (1-x^2) else -Real.sqrt (1-x^2)⟩
def side (n j : ℕ) (b : Bool) (z : ℂ) : ℝ :=
  if j = 0 ∨ j = n then (if b then 1 else 0)
  else max 0 (if b then z.im else -z.im)

def weight (i : Idx n) (z : ℂ) : ℝ :=
  if i.2.1.val % 2 = i.1.val then
    max 0 (1 - |coord n z - (i.2.1.val:ℝ)|) * side n i.2.1.val i.2.2 z
  else 0

lemma unit_sq {z : ℂ} (h : ‖z‖ = 1) : z.re ^ 2 + z.im ^ 2 = 1 := by
  rw [sq,sq,← Complex.normSq_apply,← Complex.sq_norm,h,one_pow]

include hn in
lemma point_bound (j : Fin (n+1)) : -(1:ℝ) ≤ point n j.val ∧ point n j.val ≤ 1 := by
  have h : (0:ℝ) < n := by exact_mod_cast hn
  have hj : (j.val:ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
  unfold point
  have hx : 2 * (j.val:ℝ) / n ≤ 2 := (div_le_iff₀ h).mpr (by linarith)
  have hy : 0 ≤ 2 * (j.val:ℝ) / n := by positivity
  constructor <;> linarith

include hn in
lemma centre_unit (i : Idx n) : ‖centre i‖ = 1 := by
  obtain ⟨h1,h2⟩ := point_bound hn i.2.1
  have h3 : 0 ≤ 1 - (point n i.2.1.val)^2 := by nlinarith
  rw [Complex.norm_def,Complex.normSq_apply,← sq,← sq]
  dsimp only [centre]
  split <;> simp only [neg_sq,Real.sq_sqrt h3,add_sub_cancel] <;> ring_nf
  all_goals exact Real.sqrt_one

lemma side_nonneg (j : ℕ) (b : Bool) (z : ℂ) : 0 ≤ side n j b z := by
  unfold side
  split
  · split <;> simp
  · exact le_max_left _ _

lemma weight_nonneg (i : Idx n) (z : ℂ) : 0 ≤ weight i z := by
  unfold weight
  split
  · exact mul_nonneg (le_max_left _ _) (side_nonneg _ _ _)
  · exact le_rfl

lemma weight_cont (i : Idx n) : Continuous (weight i) := by
  have h : Continuous (side n i.2.1.val i.2.2) := by
    unfold side
    by_cases he : i.2.1.val = 0 ∨ i.2.1.val = n
    · simp only [he,↓reduceIte]; exact continuous_const
    · simp only [he,↓reduceIte]
      cases hi : i.2.2 <;> simp only [Bool.false_eq_true,↓reduceIte] <;> fun_prop
  unfold weight coord
  by_cases hc : i.2.1.val % 2 = i.1.val
  · simp only [hc,↓reduceIte]; exact Continuous.mul (by fun_prop) h
  · simp only [hc,↓reduceIte]; exact continuous_const

lemma of_pos {i : Idx n} {z : ℂ} (h : 0 < weight i z) :
    i.2.1.val % 2 = i.1.val ∧ |coord n z - (i.2.1.val:ℝ)| < 1 ∧ 0 < side n i.2.1.val i.2.2 z := by
  unfold weight at h
  split at h
  · rename_i he
    have hh := pos_of_mul_pos_left h (side_nonneg _ _ _)
    have h' := pos_of_mul_pos_right h (le_max_left _ _)
    exact ⟨he,by simpa only [lt_max_iff,lt_self_iff_false,false_or,sub_pos] using hh,h'⟩
  · exact (lt_irrefl _ h).elim

lemma disjoint (c : Fin 2) {i j : Cell n} (hij : i ≠ j) (z : ℂ) :
    weight (c,i) z * weight (c,j) z = 0 := by
  by_contra he
  have hi := lt_of_le_of_ne (weight_nonneg (c,i) z) (left_ne_zero_of_mul he).symm
  have hj := lt_of_le_of_ne (weight_nonneg (c,j) z) (right_ne_zero_of_mul he).symm
  obtain ⟨hc,hi',ha⟩ := of_pos hi
  obtain ⟨hc',hj',hb⟩ := of_pos hj
  dsimp only at hc hi' ha hc' hj' hb
  obtain ⟨hl,hu⟩ := abs_lt.mp hi'
  obtain ⟨hl',hu'⟩ := abs_lt.mp hj'
  have hij' : i.1.val < j.1.val + 2 := by exact_mod_cast (show (i.1.val:ℝ) < j.1.val + 2 by linarith)
  have hji' : j.1.val < i.1.val + 2 := by exact_mod_cast (show (j.1.val:ℝ) < i.1.val + 2 by linarith)
  have heq : i.1 = j.1 := Fin.ext (by omega)
  apply hij
  refine Prod.ext heq ?_
  rw [heq] at ha
  unfold side at ha hb
  cases h1 : i.2 <;> cases h2 : j.2 <;> try rfl
  all_goals
    simp only [h1,h2,Bool.false_eq_true,↓reduceIte] at ha hb
    split at ha <;> rename_i hh <;> simp only [hh,↓reduceIte] at hb <;>
      simp at ha hb
    linarith

end
end EW.Mesh
