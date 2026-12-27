module

public import EW.PatchCovariance

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section

variable {N : Type} [Group N] {A : Type*} [CStarAlgebra A]

namespace System

theorem covariant_of_rohlin (s : System N A) (hr : Rich N) (ha : s.Rohlin) : s.Covariant := by
  intro K hK ε he
  let δ := ε/4
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨k,hk,hk',ht⟩ := ha δ hδ
  obtain ⟨P,hP,hKP,b,f,hd⟩ := s.cycles hr K hk
  obtain ⟨L,hL,h⟩ := support_all hr (fun t : Rungs k × P => f t.1 t.2)
    (fun t => hd.cnj t.1 t.2)
  obtain ⟨r,hT⟩ := ht L
  have hs := fun i g => h (i,g)
  have hc := tower_comm hT hs
  refine ⟨P,_,hP,patch hT.orth hc,b,
    patch_unit hT.orth hc (fun i a => (hd.cnj i a).unit),
    patch_in hT.orth hc hT.inside (fun i a => (hd.cnj i a).mem),?_,?_⟩
  · intro x hx
    let a : P := ⟨x,hKP hx⟩
    refine ⟨a,patch_fix hT.orth hc _ (fun i => hd.keep i a hx) ?_⟩
    let i : Rungs k := .inl ⟨0,hk⟩
    have hh : s.p L * (s.u x - 1) = s.u x - 1 := by
      have hh' := (hs i a).1.2
      rw [hd.keep i a hx] at hh'
      exact hh'
    calc
      _ = (∑ j, r j) * (s.p L*(s.u x-1)) := by rw [hh]
      _ = _ := by rw [← mul_assoc,hT.cover,hh]
  · intro g
    exact (patch_bound hT hd hs hδ hk' g).trans_lt (by unfold δ; linarith)

end System

namespace Stage
theorem rank_of_rohlin [PartialOrder A] [StarOrderedRing A] {U : G →* A}
    {τ : A →ₗ[ℂ] ℂ} (ht : Tracial τ) (hd : Delta U τ) (hU : ∀ g, U g ∈ unitary A)
    (hden : Dense (Submodule.span ℂ (Set.range U) : Set A)) (h : (crossed U hU).Rohlin) :
    RankLE A 1 :=
  rank_of_covariant ht hd hU hden ((crossed U hU).covariant_of_rohlin rich h)
end Stage
end
end EW
