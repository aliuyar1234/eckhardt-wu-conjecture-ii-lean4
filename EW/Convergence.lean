module

public import EW.UCP
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section
open scoped CStarAlgebra ComplexOrder

variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

open Filter Topology

lemma unit_mul_tendsto {f : ℕ → A →ₗ[ℂ] B} (h : ∀ n, Gram (f n)) (hu : ∀ n, f n 1 = 1)
    {x y : A} (hx : x ∈ unitary A) (hy : y ∈ unitary A) {u v : B} (hv : v ∈ unitary B)
    (hu' : Tendsto (fun n => f n x) atTop (𝓝 u)) (hv' : Tendsto (fun n => f n y) atTop (𝓝 v)) :
    Tendsto (fun n => f n (x*y)) atTop (𝓝 (u*v)) := by
  have ht := (tendsto_const_nhds (x := (1:B)) (f := atTop)).sub (hv'.star.mul hv')
  rw [show star v * v = 1 from hv.1, sub_self] at ht
  have h0 := ht.norm.sqrt
  rw [norm_zero,Real.sqrt_zero] at h0
  have hd : Tendsto (fun n => f n (x*y) - f n x * f n y) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h0
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    have hb := (h n).defect (hu n) hx y
    rw [show star y * y = 1 from hy.1,hu n] at hb
    exact hb
  simpa only [zero_add, sub_add_cancel] using hd.add (hu'.mul hv')

variable {G : Type*} [Group G] {U : G →* A} {S : Set G} {f : ℕ → A →ₗ[ℂ] A}

omit [PartialOrder A] [StarOrderedRing A] in
lemma unit_inv (hU : ∀ g, U g ∈ unitary A) (g : G) : U g⁻¹ = star (U g) := by
  have h := (hU g).2
  calc
    _ = U g⁻¹ * (U g * star (U g)) := by rw [h,mul_one]
    _ = _ := by rw [← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]

lemma on_group (hU : ∀ g, U g ∈ unitary A) (hS : Subgroup.closure S = ⊤)
    (h : ∀ n, Gram (f n)) (hu : ∀ n, f n 1 = 1)
    (hs : ∀ s ∈ S, Tendsto (fun n => f n (U s)) atTop (𝓝 (U s)))
    (g : G) : Tendsto (fun n => f n (U g)) atTop (𝓝 (U g)) := by
  have hg : g ∈ Subgroup.closure S := by rw [hS]; exact Subgroup.mem_top _
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact hs x hx
  | one => simp only [map_one,hu]; exact tendsto_const_nhds
  | mul x y _ _ ih ih' =>
    rw [map_mul]
    exact unit_mul_tendsto h hu (hU x) (hU y) (hU y) ih ih'
  | inv x _ ih =>
    simp only [unit_inv hU,fun n => (h n).star_eq]
    exact ih.star

omit [PartialOrder A] [StarOrderedRing A] in
lemma on_span (hg : ∀ g, Tendsto (fun n => f n (U g)) atTop (𝓝 (U g))) {x : A}
    (hx : x ∈ Submodule.span ℂ (Set.range U)) : Tendsto (fun n => f n x) atTop (𝓝 x) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g,rfl⟩ := hx
    exact hg g
  | zero => simp only [map_zero]; exact tendsto_const_nhds
  | add x y _ _ ih ih' => simp only [map_add]; exact ih.add ih'
  | smul a x _ ih => simp only [map_smul]; exact ih.const_smul a

lemma on_algebra (hd : Dense (Submodule.span ℂ (Set.range U) : Set A))
    (h : ∀ n, Gram (f n)) (hu : ∀ n, f n 1 = 1)
    (hg : ∀ g, Tendsto (fun n => f n (U g)) atTop (𝓝 (U g))) (x : A) :
    Tendsto (fun n => f n x) atTop (𝓝 x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨y,hy,hy'⟩ := Metric.dense_iff.mp hd x (ε/3) (by linarith)
  have hyx := Metric.mem_ball.mp hy
  filter_upwards [Metric.tendsto_nhds.mp (on_span hg hy') (ε/3) (by linarith)] with n hn
  have hf : dist (f n x) (f n y) ≤ dist y x := by
    rw [dist_comm y,dist_eq_norm,dist_eq_norm,← map_sub]
    exact (h n).norm_le (hu n) _
  linarith [dist_triangle (f n x) (f n y) x,dist_triangle (f n y) y x]

end
end EW
