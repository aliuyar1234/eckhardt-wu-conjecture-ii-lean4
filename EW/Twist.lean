module

public import EW.Windows

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section

variable {N : Type} [Group N] {A : Type*} [CStarAlgebra A]

variable {β : Aut A}

lemma pow_act (β : Aut A) (m n : ℕ) (x : A) : (β^(m+n)) x = (β^m) ((β^n) x) := by
  rw [pow_add,StarAlgEquiv.mul_apply]

lemma pow_succ_act (β : Aut A) (n : ℕ) (x : A) : (β^(n+1)) x = β ((β^n) x) := by
  rw [pow_succ',StarAlgEquiv.mul_apply]

lemma pow_act_succ (β : Aut A) (n : ℕ) (x : A) : (β^(n+1)) x = (β^n) (β x) := by
  rw [pow_succ,StarAlgEquiv.mul_apply]

lemma pow_fix (β : Aut A) {x : A} (h : β x = x) (m : ℕ) : (β^m) x = x := by
  induction m with
  | zero => rw [pow_zero]; rfl
  | succ m ih => rw [pow_succ_act,ih,h]

lemma pow_back (β : Aut A) (n : ℕ) (x : A) : (β^(n+1)).symm x = β.symm ((β^n).symm x) := by
  apply EquivLike.injective (β^(n+1))
  rw [StarAlgEquiv.apply_symm_apply,pow_act_succ,StarAlgEquiv.apply_symm_apply,
    StarAlgEquiv.apply_symm_apply]

lemma commuted_by (β : Aut A) {x y : A} (h : Commute x (β.symm y)) : Commute (β x) y := by
  have hh := permute_commute β h
  rwa [StarAlgEquiv.apply_symm_apply] at hh

namespace System

def Stable (s : System N A) (β : Aut A) : Prop := ∀ x ∈ s.C, β x ∈ s.C

variable {s : System N A}

lemma Stable.iterate (h : s.Stable β) (m : ℕ) : s.Stable (β^m) := by
  intro x hx
  induction m with
  | zero => rw [pow_zero]; exact hx
  | succ m ih => rw [pow_succ_act]; exact h _ ih

lemma Stable.twist (h : s.Stable β) {z : A} (hz : z ∈ unitary A) (hi : z ∈ s.C) :
    s.Stable (Ad hz * β) := fun _ hx => ad_mem _ hi (h _ hx)

lemma stable_twist (s : System N A) {z : A} (hz : z ∈ unitary A) (h : z ∈ s.C) :
    s.Stable (Ad hz * s.θ) := fun _ hx => ad_mem _ h (s.forward hx)

lemma stable_back (s : System N A) {z : A} (hz : z ∈ unitary A) (h : z ∈ s.C) :
    s.Stable (Ad hz * s.θ).symm :=
  fun _ hx => s.backward (s.C.mul_mem (s.C.mul_mem (s.C.star_mem' h) hx) h)

lemma buffer (s : System N A) (hr : Rich N) {z : A} (hz : z ∈ unitary A) (h : z ∈ s.C)
    (K : Subgroup N) [Finite K] (r : ℕ) :
    ∃ (L : Subgroup N) (_ : Finite L), K ≤ L ∧ z ∈ s.D L ∧
      ∀ i ≤ r, ∀ g ∈ K, ((Ad hz*s.θ)^i).symm (s.u g) ∈ s.D L := by
  let β := Ad hz * s.θ
  have hb (i : ℕ) (g : K) : (β^i).symm (s.u g.val) ∈ s.C := by
    induction i with
    | zero => rw [pow_zero]; exact s.mem _
    | succ i ih => rw [pow_back]; exact s.stable_back hz h _ ih
  obtain ⟨t,ht,ht'⟩ := coeff_capture s.u s.unit h
  obtain ⟨v,hv,hv'⟩ := coeff_capture_all s.u s.unit
    (fun p : Fin (r+1) × K => (β^p.1.val).symm (s.u p.2.val)) (fun p => hb _ _)
  let L := Subgroup.closure ((K : Set N) ∪ t ∪ v)
  have hL : Finite L := hr.localFinite _ (((Set.toFinite (K : Set N)).union ht).union hv)
  have hK : K ≤ L := fun _ hx => Subgroup.subset_closure (.inl (.inl hx))
  refine ⟨L,hL,hK,ht' L (fun _ hx => Subgroup.subset_closure (.inl (.inr hx))),?_⟩
  intro i hi g hg
  exact hv' L (fun _ hx => Subgroup.subset_closure (.inr hx)) (⟨i,by omega⟩,⟨g,hg⟩)

end System
end
end EW
