module

public import EW.Convergence

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section
open scoped CStarAlgebra
open Filter Topology
universe u

def RankLE (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (d : ℕ) : Prop :=
  ∀ (F : Set A), F.Finite → ∀ ε : ℝ, 0 < ε →
    ∃ (D : Type u) (_ : CStarAlgebra D) (_ : PartialOrder D) (_ : StarOrderedRing D)
      (_ : FiniteDimensional ℂ D)
      (ψ : A →CP (Fin (d+1) → D)) (φ : (Fin (d+1) → D) →CP A),
        (∀ x, ‖ψ x‖ ≤ ‖x‖) ∧ (∀ y, ‖φ y‖ ≤ ‖y‖) ∧
        (∀ (i : Fin (d+1)) (x y : D), x*y = 0 →
          φ (Pi.single i x) * φ (Pi.single i y) = 0) ∧
        ∀ x ∈ F, ‖φ (ψ x) - x‖ < ε

variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {d : ℕ}

def Structured (d : ℕ) (f : A →ₗ[ℂ] A) : Prop :=
  ∃ (D : Type u) (_ : CStarAlgebra D) (_ : PartialOrder D) (_ : StarOrderedRing D)
    (_ : FiniteDimensional ℂ D)
    (ψ : A →ₗ[ℂ] (Fin (d+1) → D)) (φ : (Fin (d+1) → D) →ₗ[ℂ] A),
    Gram ψ ∧ Gram φ ∧ ψ 1 = 1 ∧ φ 1 = 1 ∧
    (∀ (i : Fin (d+1)) (x y : D), x*y = 0 →
      φ (Pi.single i x) * φ (Pi.single i y) = 0) ∧ f = φ.comp ψ

lemma Structured.gram {f : A →ₗ[ℂ] A} (h : Structured d f) : Gram f ∧ f 1 = 1 := by
  obtain ⟨D,_,_,_,_,ψ,φ,hψ,hφ,uψ,uφ,_,rfl⟩ := h
  exact ⟨hψ.comp hφ,by rw [LinearMap.comp_apply,uψ,uφ]⟩

theorem rank_of_generators {G : Type*} [Group G] {U : G →* A} {S : Set G}
    (hU : ∀ g, U g ∈ unitary A) (hd : Dense (Submodule.span ℂ (Set.range U) : Set A))
    (hS : Subgroup.closure S = ⊤)
    (ha : ∀ ε : ℝ, 0 < ε → ∃ f : A →ₗ[ℂ] A, Structured d f ∧ ∀ s ∈ S, ‖f (U s)-U s‖ < ε) :
    RankLE A d := by
  choose f hf h using fun n : ℕ => ha (1/(n+1)) (by positivity)
  have hs (s : G) (h' : s ∈ S) : Tendsto (fun n => f n (U s)) atTop (𝓝 (U s)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ => norm_nonneg _)
      (fun n => (h n s h').le) tendsto_one_div_add_atTop_nhds_zero_nat
  have hp := fun n => (hf n).gram.1
  have hu := fun n => (hf n).gram.2
  have ht := on_algebra hd hp hu (on_group hU hS hp hu hs)
  intro F hF ε he
  have hev : ∀ᶠ n in atTop, ∀ x ∈ F, ‖f n x - x‖ < ε := by
    apply (eventually_all_finite hF).mpr
    intro x _
    simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp (ht x) ε he
  obtain ⟨n,hn⟩ := hev.exists
  obtain ⟨D,c,o,p,fd,ψ,φ,hψ,hφ,uψ,uφ,hz,heq⟩ := hf n
  exact ⟨D,c,o,p,fd,hψ.cp,hφ.cp,hψ.norm_le uψ,hφ.norm_le uφ,hz,by rw [heq] at hn; exact hn⟩

end
end EW
