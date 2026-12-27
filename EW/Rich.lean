module

public import EW.Conjugacy

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section
open Subgroup Equiv Equiv.Perm
open scoped Classical

structure Rich (N : Type) [Group N] : Prop where
  localFinite : LF N
  ample (A : Type) [Group A] [Finite A] : ∃ f : A →* N, Function.Injective f
  hom (A : Type) [Group A] [Finite A] (f g : A →* N) :
    Function.Injective f → Function.Injective g → ∃ z : N, ∀ a, z * f a = g a * z
  simpleOver (s : Set N) : s.Finite → ∃ K : Subgroup N, Finite K ∧ IsSimpleGroup K ∧
    Even (Nat.card K) ∧ s ⊆ K

namespace Stage
theorem ample (A : Type) [Group A] [Finite A] : ∃ f : A →* H, Function.Injective f := by
  let := Fintype.ofFinite A
  let n := Fintype.card A
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card A ≤
    Fintype.card (B n) from (Nat.le_add_right n 16).trans (lower n))
  let p := (Perm.extendDomainHom e.toEquivRange).comp (MulAction.toPermHom A A)
  have hi : Function.Injective p := by
    intro x y he
    have hh := congrArg (fun q : Perm (B n) => q (e.toEquivRange 1).val) he
    simp only [p, MonoidHom.comp_apply, Perm.extendDomainHom_apply,
      Perm.extendDomain_apply_image] at hh
    have hx : x*1 = y*1 := e.toEquivRange.injective (Subtype.ext hh)
    simpa using hx
  exact ⟨(j (n+1)).comp ((diagPerm (B n)).comp p),
    (j_inj _).comp (diagPerm_inj.comp hi)⟩

lemma hom (A : Type) [Group A] [Finite A] (f g : A →* H)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ z : H, ∀ a, z * f a = g a * z := by
  obtain ⟨n,hn⟩ := into_positive (Sum.elim f g)
  let u := (α^n : MulAut H)
  obtain ⟨f',hf'⟩ := lift_hom (j (2*n)) (j_inj _) (u.toMonoidHom.comp f)
    (fun x => hn (.inl x))
  obtain ⟨g',hg'⟩ := lift_hom (j (2*n)) (j_inj _) (u.toMonoidHom.comp g)
    (fun x => hn (.inr x))
  have hi : Function.Injective f' := by
    intro x y hh
    exact hf (u.injective ((hf' x).symm.trans ((congrArg _ hh).trans (hf' y))))
  have hi' : Function.Injective g' := by
    intro x y hh
    exact hg (u.injective ((hg' x).symm.trans ((congrArg _ hh).trans (hg' y))))
  obtain ⟨z,hz⟩ := two_conj hi hi'
  let t := j (2*n+1) z
  refine ⟨u.symm t, fun a => ?_⟩
  apply u.injective
  rw [map_mul, map_mul, u.apply_symm_apply]
  have hw : z * step (2*n) (f' a) = step (2*n) (g' a) * z := hz a
  have hh := congrArg (j (2*n+1)) hw
  rw [map_mul, map_mul, j_step, j_step, hf', hg'] at hh
  exact hh

theorem rich : Rich H where
  localFinite := locallyFinite
  ample := ample
  hom := hom
  simpleOver s hs := by
    have : Finite s := Set.finite_coe_iff.mpr hs
    obtain ⟨n,q,hi,hq⟩ := capture (Subtype.val : s → H)
    let e := MonoidHom.ofInjective hi
    have : IsSimpleGroup (B n) := simple n
    refine ⟨q.range,Finite.of_equiv _ e.toEquiv,e.symm.isSimpleGroup,?_,fun x hx => hq ⟨x,hx⟩⟩
    rw [← Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card]
    exact (stage n).next.even
end Stage

namespace Rich
variable {N : Type} [Group N] (h : Rich N)
include h

theorem extend {A B : Type} [Group A] [Finite A] [Group B] [Finite B]
    {f : A →* N} (hf : Function.Injective f) {i : A →* B} (hi : Function.Injective i) :
    ∃ g : B →* N, Function.Injective g ∧ ∀ x, g (i x) = f x := by
  obtain ⟨e,he⟩ := h.ample B
  obtain ⟨z,hz⟩ := h.hom A (e.comp i) f (he.comp hi) hf
  refine ⟨(MulAut.conj z).toMonoidHom.comp e,(MulAut.conj z).injective.comp he,fun x => ?_⟩
  change z * (e.comp i) x * z⁻¹ = f x
  rw [hz,mul_inv_cancel_right]

theorem independent {A : Type} [Group A] [Finite A] (K : Subgroup N) [Finite K] :
    ∃ f : A →* N, Function.Injective (fun w : K × A => w.1.val * f w.2) ∧
    ∀ x ∈ K, ∀ a, Commute x (f a) := by
  obtain ⟨g,hg,hgK⟩ := h.extend (f := K.subtype) K.subtype_injective
    (i := MonoidHom.inl K A) (fun _ _ he => congrArg Prod.fst he)
  let f := g.comp (MonoidHom.inr K A)
  have hmf (x : K) (y : A) : x.val * f y = g (x,y) := by
    change K.subtype x * g (1,y) = _
    rw [← hgK, ← map_mul]
    simp
  refine ⟨f, fun x y he => hg ((hmf x.1 x.2).symm.trans (he.trans (hmf y.1 y.2))), ?_⟩
  intro x hx a
  change (⟨x,hx⟩ : K).val * f a = g (1,a) * K.subtype ⟨x,hx⟩
  rw [hmf, ← hgK, ← map_mul]
  simp

end Rich
end
end EW
