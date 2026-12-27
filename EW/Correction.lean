module

public import EW.Average
public import EW.NoGrowth

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section

variable {N : Type} [Group N] {A : Type*} [CStarAlgebra A]

namespace System

def Covariant (s : System N A) : Prop :=
  ∀ (K : Subgroup N) [Finite K] (ε : ℝ), 0 < ε →
  ∃ (P : Type) (_ : Group P) (_ : Finite P) (φ : P →* A) (b : P),
    (∀ g, φ g ∈ unitary A) ∧ (∀ g, φ g ∈ s.C) ∧
    (∀ x ∈ K, ∃ g, φ g = s.u x) ∧
    ∀ g, ‖s.θ (φ g) - φ (b*g*b⁻¹)‖ < ε

variable (s : System N A)

lemma polar_mem [PartialOrder A] [StarOrderedRing A] (hl : LF N) {x : A}
    (hx : x ∈ s.C) (hu : IsUnit x) : polar x ∈ s.C := by
  obtain ⟨t,ht,he⟩ := coeff_capture s.u s.unit hx
  let K := Subgroup.closure t
  have : Finite K := hl t ht
  exact s.DC K (polar_in (he K Subgroup.subset_closure) hu)

lemma exact_commutator {P : Type} [Group P] {φ : P →* A} (hφ : ∀ g, φ g ∈ unitary A)
    {b g : P} {v : A} (hm : v*s.θ (φ g) = φ (b*g*b⁻¹)*v) :
    Commute (star (φ b)*v*s.T) (φ g) := by
  have he : star (φ b) * φ (b*g*b⁻¹) = φ g * star (φ b) := by
    rw [map_mul,map_mul,unit_inv hφ,← mul_assoc,← mul_assoc,Unitary.star_mul_self_of_mem (hφ b),one_mul]
  change _ * φ g = φ g * _
  rw [mul_assoc,← ad_move s.uT,← mul_assoc,mul_assoc (star (φ b)),hm,← mul_assoc,he]
  simp only [mul_assoc]

theorem of_covariant (hl : LF N) (ha : s.Covariant) : s.Local := by
  let := CStarAlgebra.spectralOrder A
  let := CStarAlgebra.spectralOrderedRing A
  intro K hK ε he
  obtain ⟨δ,hd,hδ⟩ := polar_delta A he
  obtain ⟨P,_,hP,φ,b,hφ,hin,hfix,h⟩ := ha K δ hd
  let := Fintype.ofFinite P
  let f : P →* A := s.θ.toStarAlgHom.toAlgHom.toMonoidHom.comp φ
  let g : P →* A := φ.comp (MulAut.conj b).toMonoidHom
  have hf (a : P) : f a ∈ unitary A := Unitary.map_mem s.θ (hφ _)
  have hg (a : P) : g a ∈ unitary A := hφ _
  have hm : matchAvg f g ∈ s.C :=
    avg_in (fun i => s.C.mul_mem (hin _) (s.C.star_mem' (s.forward (hin i))))
  obtain ⟨hu,hn⟩ := hδ _ (match_near (g := g) hf h)
  exact ⟨P,_,hP,φ,b,polar (matchAvg f g),hφ,hin,hfix,polar_unit hu,
    s.polar_mem hl hm hu,hn,fun a => s.exact_commutator hφ
      (polar_move hu (match_move (g := g) hf a) (match_move_star hf hg a))⟩

end System

namespace Stage

open SemidirectProduct

theorem rank_of_covariant [PartialOrder A] [StarOrderedRing A] {U : G →* A}
    {τ : A →ₗ[ℂ] ℂ} (ht : Tracial τ) (hd : Delta U τ) (hU : ∀ g, U g ∈ unitary A)
    (hden : Dense (Submodule.span ℂ (Set.range U) : Set A)) (h : (crossed U hU).Covariant) :
    RankLE A 1 := by
  apply rank_of_circle_local ht hU hden S_gen
  have : Finite (j 0).range := Set.finite_coe_iff.mpr (Set.finite_range (j 0))
  apply local_to_circle hU hd locallyFinite ((crossed U hU).of_covariant locallyFinite h)
    (K := (j 0).range)
  rintro g (hg|⟨b,hb⟩)
  · exact ⟨1,Subgroup.one_mem _,by rw [map_one,one_mul]; exact hg⟩
  · exact ⟨j 0 b,⟨b,rfl⟩,hb.symm⟩

end Stage
end
end EW
