module

public import EW.Extend
public import EW.WindowMap
public import EW.Folner
public import EW.RankGroup

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section

open scoped ComplexOrder CStarAlgebra InnerProductSpace Classical

variable {G : Type} [Group G]

open Filter Topology
variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B] {U : G →* A} {V : G →* B}
    {f : ℕ → A →ₗ[ℂ] B}

variable [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]

lemma spanning_limit (hU : ∀ g, U g ∈ unitary A) (hV : ∀ g, V g ∈ unitary B)
    {S : Set G} (hS : Subgroup.closure S = ⊤)
    (h : ∀ n, Gram (f n)) (hu : ∀ n, f n 1 = 1)
    (hs : ∀ s ∈ S, Tendsto (fun n => f n (U s)) atTop (𝓝 (V s))) (g : G) :
    Tendsto (fun n => f n (U g)) atTop (𝓝 (V g)) := by
  have hg : g ∈ Subgroup.closure S := by rw [hS]; exact Subgroup.mem_top _
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact hs x hx
  | one => simp only [map_one,hu]; exact tendsto_const_nhds
  | mul x y _ _ ih ih' =>
    rw [map_mul,map_mul]
    exact unit_mul_tendsto h hu (hU x) (hU y) (hV y) ih ih'
  | inv x _ ih =>
    simp only [unit_inv hU,unit_inv hV,fun n => (h n).star_eq]
    exact ih.star

lemma extend_limit (hd : Dense (Submodule.span ℂ (Set.range U) : Set A))
    (h : ∀ n, Gram (f n)) (hu : ∀ n, f n 1 = 1)
    (ht : ∀ g, Tendsto (fun n => f n (U g)) atTop (𝓝 (V g))) :
    ∃! π : A →⋆ₐ[ℂ] B, ∀ g, π (U g) = V g := by
  have hf := fun n => (h n).norm_le (hu n)
  choose l hl using cauchy_limit hd hf ht
  let L : A →ₗ[ℂ] B := {
    toFun := l
    map_add' x y := tendsto_nhds_unique (hl _) (by simp only [map_add]; exact (hl x).add (hl y))
    map_smul' c x := tendsto_nhds_unique (hl _) (by simp only [map_smul]; exact (hl x).const_smul c)
  }
  have hc : Continuous L :=
    (L.mkContinuous 1 (fun x => by rw [one_mul]; exact le_of_tendsto' (hl x).norm (fun n => hf n x))).continuous
  have he (g : G) : L (U g) = V g := tendsto_nhds_unique (hl _) (ht g)
  have ho : L 1 = 1 := tendsto_nhds_unique (hl _) (by simp only [hu]; exact tendsto_const_nhds)
  have hs (x : A) : L (star x) = star (L x) :=
    tendsto_nhds_unique (hl _) (by simp only [fun n => (h n).star_eq]; exact (hl x).star)
  let π : A →⋆ₐ[ℂ] B := ⟨AlgHom.ofLinearMap L ho (dense_mul hd hc he),hs⟩
  have hπ (g : G) : π (U g) = V g := he _
  exact ⟨π,hπ,fun _ hρ => unique_extension hd hρ hπ⟩

namespace Stage

lemma finite_approx (V : Stage.G →* B) (hv : ∀ g, V g ∈ unitary B) (n : ℕ) :
    ∃ u : reduced Stage.G →ₗ[ℂ] B, Gram u ∧ u 1 = 1 ∧
      ∀ g ∈ S, u (left Stage.G g) = (1-1/((n:ℝ)+1)) • V g := by
  obtain ⟨K,hK,h⟩ := folner n
  let := Fintype.ofFinite K
  exact ⟨normalizedWindow V (block Stage.α n K),normalizedWindow_gram _ _,
    normalizedWindow_one V hv (block_injective _ _ _),fun _ hg =>
      window_shift V hv (block_injective _ _ _) (h _ hg)⟩

theorem universal.{w} : Universal.{w,0} (left Stage.G) := by
  intro B hB V hv
  let := CStarAlgebra.spectralOrder B
  let := CStarAlgebra.spectralOrderedRing B
  let := CStarAlgebra.spectralOrder (reduced Stage.G)
  let := CStarAlgebra.spectralOrderedRing (reduced Stage.G)
  choose u hu h1 hs using finite_approx V hv
  apply extend_limit (V := V) (left_dense _) hu h1
  apply spanning_limit left_unit hv S_gen hu h1
  intro g hg
  have ht := (tendsto_const_nhds (x := (1:ℝ)) (f := atTop)).sub
    tendsto_one_div_add_atTop_nhds_zero_nat
  simp only [fun n => hs n g hg]
  simpa only [sub_zero,one_smul] using ht.smul_const (V g)

end Stage
end
end EW
