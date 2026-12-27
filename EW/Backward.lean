module

public import EW.Split

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section

variable {N : Type} [Group N] {A : Type*} [CStarAlgebra A]

variable {s : System N A} {E F K : Subgroup N} {β : Aut A} {a b r : ℕ}

def Backwards (s : System N A) (E F : Subgroup N) (β : Aut A) (a : ℕ) :=
  ∀ i ≤ a, ∀ g ∈ E, (β^i).symm (s.u g) ∈ s.D F

lemma backward_group (s : System N A) (hr : Rich N) (E : Subgroup N) [Finite E] (a : ℕ) :
    ∃ (F : Subgroup N) (_ : Finite F), E ≤ F ∧ Backwards s E F s.θ a := by
  let f (z : Fin (a+1) × E) := (s.α^z.1.val).symm z.2.val
  let F := Subgroup.closure (Set.range f ∪ (E : Set N))
  have h : Finite F := hr.localFinite _ ((Set.finite_range f).union (Set.toFinite (E : Set N)))
  refine ⟨F,h,fun _ hg => Subgroup.subset_closure (.inr hg),fun i hi g hg => ?_⟩
  rw [s.back_pow]
  exact s.memD (Subgroup.subset_closure (.inl ⟨(⟨i,by omega⟩,⟨g,hg⟩),rfl⟩))

lemma Backwards.twist (h : Backwards s E F β a) {z : A} (hz : z ∈ unitary A) (hc : Central s F z) :
    Backwards s E F (Ad hz * β) a := by
  intro i hi g hg
  suffices hh : ((Ad hz * β)^i).symm (s.u g) = (β^i).symm (s.u g) by rw [hh]; exact h i hi g hg
  induction i with
  | zero => rw [pow_zero,pow_zero]
  | succ i ih =>
    rw [pow_back,pow_back β,ih (by omega)]
    have he := ad_fix hz (hc _ (h i (by omega) g hg))
    apply EquivLike.injective (Ad hz * β)
    rw [StarAlgEquiv.apply_symm_apply,StarAlgEquiv.mul_apply,StarAlgEquiv.apply_symm_apply,he]

lemma Backwards.moves (h : Backwards s E F β a) {v : A} (hc : Central s F v)
    {i : ℕ} (hi : i ≤ a) : Central s E ((β^i) v) :=
  Central.of_group (fun _ hg => commuted_by _ (hc _ (h i hi _ hg)))

namespace Sweep
variable [Finite K] {e v : ℕ → A} (h : Sweep s β K (b*a) r e v)
include h

lemma reserve (hE : E ≤ K) (hp : β (s.p K) = s.p K)
    (ha : 0 < a) (hm : Move s K F a b e) :
    ∃ q : A, ∃ R : ℕ → A, ∃ w ∈ s.C,
      Split s E (Ad h.C_unit * β) a (s.p K) q R ∧
      Initial q w ∧ R 0*w=w ∧ Central s F w := by
  obtain ⟨w,hw,hi,hr,hc⟩ := hm
  refine ⟨_,_,w,hw,(h.split hE hp).group,hi,?_,Central.of_group hc⟩
  rw [group_stride _ ha,← Finset.mul_sum,hr]

end Sweep
end
end EW
