module

public import EW.Sampling

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section
open scoped CStarAlgebra ComplexOrder
open Filter Topology Mesh
universe u

variable {A B : Type u} [CStarAlgebra A] [CStarAlgebra B] {V : A}
    (hv : V ∈ unitary A) {τ : A →ₗ[ℂ] ℂ} {σ : B →⋆ₐ[ℂ] A}
    (ht : Tracial τ) (hf : FaithfulOn τ σ)
    (hc : ∀ b, Commute (σ b) V) (hp : ∀ (b : B) (l : ℕ), τ (σ b * V^(l+1)) = 0)

include hv in
lemma mesh_approx {δ : ℝ} (hd : 0 < δ) :
    ∃ n : ℕ, 0 < n ∧ ∃ m : ℕ, ‖fejer m • (∑ i : Idx n, centre i • H hv i) - V‖ < δ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (4 / (δ/2)^2)
  have hn' := (div_lt_iff₀ (by positivity : 0 < (δ/2)^2)).mp hn
  have hn0 : 0 < n := by
    by_contra! h
    have := Nat.eq_zero_of_le_zero h
    subst n
    norm_num at hn'
  refine ⟨n,hn0,?_⟩
  let W := (∑ i : Idx n, centre i • H hv i)
  have he : ‖W-V‖ ≤ δ / 2 := H_error hv hn0 (by positivity) hn'
  have ht := fejer_tendsto.smul (tendsto_const_nhds (x := W))
  rw [one_smul] at ht
  obtain ⟨m,hm⟩ := (Metric.tendsto_nhds.mp ht (δ/2) (by positivity)).exists
  refine ⟨m,?_⟩
  rw [dist_eq_norm] at hm
  exact lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _ W _) (by
    change ‖fejer m • W-W‖ + ‖W-V‖ < δ
    linarith)

variable [PartialOrder A] [StarOrderedRing A]

include hv ht hf hc hp in
lemma circle_approx [FiniteDimensional ℂ B] {δ : ℝ} (hd : 0 < δ) :
    ∃ f : A →ₗ[ℂ] A, Structured 1 f ∧ (∀ b, f (σ b) = σ b) ∧
      ∀ b, ‖σ b‖ ≤ 1 → ‖f (σ b*V) - σ b*V‖ < δ := by
  let := CStarAlgebra.spectralOrder B
  let := CStarAlgebra.spectralOrderedRing B
  obtain ⟨n,hn,m,hm⟩ := mesh_approx hv hd
  obtain ⟨E,he⟩ := hf.expectation
  let ψ := collect E V n m
  let φ := interpolate hv σ n
  refine ⟨φ.comp ψ,?_,composite_fix hv σ ht hf he hc hp hn m,?_⟩
  · exact ⟨Cell n → B,inferInstance,inferInstance,inferInstance,inferInstance,ψ,φ,
      collect_gram (expect_gram ht hf he) V n m,interpolate_gram hv σ hc n,
      collect_one hv σ ht hf he hp hn m,interpolate_one hv σ n,interpolate_zero hv σ hc,rfl⟩
  · intro b hb
    dsimp only [φ,ψ,LinearMap.comp_apply]
    rw [composite_value hv σ ht hf he hc hp hn,← mul_sub]
    exact lt_of_le_of_lt ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hb)) hm

omit [PartialOrder A] [StarOrderedRing A] in
def CircleLocal {G : Type*} [Group G] (τ : A →ₗ[ℂ] ℂ) (U : G →* A) (S : Set G) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (B : Type u) (_ : CStarAlgebra B) (_ : FiniteDimensional ℂ B)
    (σ : B →⋆ₐ[ℂ] A) (V : A),
    V ∈ unitary A ∧ FaithfulOn τ σ ∧ (∀ b, Commute (σ b) V) ∧
      (∀ (b : B) (l : ℕ), τ (σ b * V^(l+1)) = 0) ∧
      ∀ s ∈ S, ∃ b, ‖σ b‖ ≤ 1 ∧ ‖U s - σ b*V‖ < ε

include ht in
theorem rank_of_circle_local {G : Type*} [Group G] {U : G →* A} {S : Set G}
    (hU : ∀ g, U g ∈ unitary A) (hd : Dense (Submodule.span ℂ (Set.range U) : Set A))
    (hS : Subgroup.closure S = ⊤) (hl : CircleLocal τ U S) : RankLE A 1 := by
  apply rank_of_generators hU hd hS
  intro ε he
  have he3 : 0 < ε/3 := by positivity
  obtain ⟨B,_,_,σ,V,hv,hf,hc,hp,h⟩ := hl _ he3
  obtain ⟨f,hf',_,hfV⟩ := circle_approx hv ht hf hc hp he3
  refine ⟨f,hf',fun s hs => ?_⟩
  obtain ⟨b,hb,hb'⟩ := h s hs
  have h1 : ‖f (U s) - f (σ b*V)‖ < ε / 3 := by
    rw [← map_sub]
    exact lt_of_le_of_lt (hf'.gram.1.norm_le hf'.gram.2 _) hb'
  have h2 := hfV b hb
  have h3 := norm_sub_le_norm_sub_add_norm_sub (f (U s)) (f (σ b*V)) (U s)
  have h4 := norm_sub_le_norm_sub_add_norm_sub (f (σ b*V)) (σ b*V) (U s)
  rw [norm_sub_rev (σ b*V) (U s)] at h4
  linarith

end
end EW
