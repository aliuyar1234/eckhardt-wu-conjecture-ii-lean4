module

public import EW.Reduced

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

lemma cauchy_limit (hd : Dense (Submodule.span ℂ (Set.range U) : Set A))
    (hf : ∀ n x, ‖f n x‖ ≤ ‖x‖)
    (ht : ∀ a, Tendsto (fun n => f n (U a)) atTop (𝓝 (V a))) (x : A) :
    ∃ z, Tendsto (fun n => f n x) atTop (𝓝 z) := by
  have hc : ∀ y ∈ Submodule.span ℂ (Set.range U), ∃ z, Tendsto (fun n => f n y) atTop (𝓝 z) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨a,rfl⟩ := hy; exact ⟨_,ht a⟩
    | zero => simp only [map_zero]; exact ⟨_,tendsto_const_nhds⟩
    | add _ _ _ _ ih ih' =>
      obtain ⟨a,ha⟩ := ih
      obtain ⟨b,hb⟩ := ih'
      simp only [map_add]
      exact ⟨_,ha.add hb⟩
    | smul a _ _ ih =>
      obtain ⟨b,hb⟩ := ih
      simp only [map_smul]
      exact ⟨_,hb.const_smul a⟩
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε he
  obtain ⟨y,hxy,hy⟩ := Metric.dense_iff.mp hd x (ε/3) (by linarith)
  obtain ⟨z,hz⟩ := hc y hy
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hz.cauchySeq (ε/3) (by linarith)
  have he' : dist x y < ε/3 := by rw [dist_comm]; exact Metric.mem_ball.mp hxy
  have h (n : ℕ) : dist (f n x) (f n y) < ε/3 := by
    rw [dist_eq_norm,← map_sub]
    exact (hf n _).trans_lt (by rwa [← dist_eq_norm])
  refine ⟨N,fun m hm n hn => ?_⟩
  have hj : dist (f n y) (f n x) < ε/3 := by rw [dist_comm]; exact h n
  linarith [h m,hN m hm n hn,dist_triangle (f m x) (f m y) (f n x),
    dist_triangle (f m y) (f n y) (f n x)]

lemma dense_mul (hd : Dense (Submodule.span ℂ (Set.range U) : Set A))
    {L : A →ₗ[ℂ] B} (hc : Continuous L) (hp : ∀ a, L (U a) = V a) (x y : A) :
    L (x*y) = L x * L y := by
  apply dense_linear hd (f := L.comp (LinearMap.mulRight ℂ y))
    (g := (LinearMap.mulRight ℂ (L y)).comp L) (hc.comp (continuous_id.mul continuous_const))
    (hc.mul continuous_const) _ x
  intro a
  apply dense_linear hd (f := L.comp (LinearMap.mulLeft ℂ (U a)))
    (g := (LinearMap.mulLeft ℂ (L (U a))).comp L) (hc.comp (continuous_const.mul continuous_id))
    (continuous_const.mul hc) _ y
  intro b
  change L (U a * U b) = L (U a) * L (U b)
  rw [← map_mul,hp,hp,hp,map_mul]

lemma unique_extension (hd : Dense (Submodule.span ℂ (Set.range U) : Set A))
    {π ρ : A →⋆ₐ[ℂ] B} (hp : ∀ g, π (U g) = V g) (hq : ∀ g, ρ (U g) = V g) : π = ρ := by
  apply StarAlgHom.ext
  exact dense_linear hd (f := π.toAlgHom.toLinearMap) (g := ρ.toAlgHom.toLinearMap)
    (map_continuous π) (map_continuous ρ) (fun g => (hp g).trans (hq g).symm)

end
end EW
