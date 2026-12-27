module

public import EW.Group
public import Mathlib.GroupTheory.Index

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section
open Subgroup Equiv Equiv.Perm
open scoped Classical

variable {X Y Z : Type} [Group X] [Group Y] [Group Z]

def cosetCoord (f : X →* Y) (w : (Y ⧸ f.range) × X) : Y :=
  f w.2 * (Quotient.out w.1)⁻¹

lemma coset_first (f : X →* Y) (w : (Y ⧸ f.range) × X) :
    (↑((cosetCoord f w)⁻¹) : Y ⧸ f.range) = w.1 := by
  rw [cosetCoord, mul_inv_rev, inv_inv, QuotientGroup.mk_mul_of_mem, QuotientGroup.out_eq']
  exact f.range.inv_mem ⟨_,rfl⟩

lemma coset_bij {f : X →* Y} (hf : Function.Injective f) : Function.Bijective (cosetCoord f) := by
  constructor
  · rintro ⟨a,x⟩ ⟨b,y⟩ h
    have hh : a = b := by
      have hw := coset_first f (a,x)
      rw [h, coset_first] at hw
      exact hw.symm
    subst b
    exact Prod.ext rfl (hf (mul_right_cancel h))
  · intro y
    let a : Y ⧸ f.range := ↑y⁻¹
    have hu : (↑(Quotient.out a) : Y ⧸ f.range) = ↑y⁻¹ := QuotientGroup.out_eq' a
    have h := f.range.inv_mem (QuotientGroup.eq.mp hu)
    rw [mul_inv_rev, inv_inv, inv_inv] at h
    obtain ⟨x,hx⟩ := h
    exact ⟨(a,x),by change f x * (Quotient.out a)⁻¹ = y; rw [hx,mul_inv_cancel_right]⟩

lemma reg_conj [Finite X] [Finite Y] {f g : X →* Y}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ r : Perm Y, ∀ x y, r (f x * y) = g x * r y := by
  let e := Equiv.ofBijective _ (coset_bij hf)
  let e' := Equiv.ofBijective _ (coset_bij hg)
  have hc : Nat.card (Y ⧸ f.range) = Nat.card (Y ⧸ g.range) := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := X))
    rw [← Nat.card_prod, ← Nat.card_prod, Nat.card_congr e, Nat.card_congr e']
  obtain ⟨q⟩ := Finite.card_eq.mp hc
  let r : Perm Y := (e.symm.trans (Equiv.prodCongr q (Equiv.refl X))).trans e'
  have hr (a : Y ⧸ f.range) (x : X) : r (cosetCoord f (a,x)) = cosetCoord g (q a,x) := by
    change e' (Equiv.prodCongr q (Equiv.refl X) (e.symm (e (a,x)))) = _
    rw [e.symm_apply_apply]
    rfl
  refine ⟨r, fun x y => ?_⟩
  obtain ⟨⟨a,z⟩,rfl⟩ := (coset_bij hf).2 y
  have hh : f x * cosetCoord f (a,z) = cosetCoord f (a,x*z) := by
    simp [cosetCoord, mul_assoc]
  rw [hh,hr,hr]
  simp [cosetCoord,mul_assoc]

lemma lift_hom (e : Y →* Z) (he : Function.Injective e) (f : X →* Z)
    (h : ∀ x, f x ∈ e.range) :
    ∃ F : X →* Y, ∀ x, e (F x) = f x := by
  let m := MonoidHom.ofInjective he
  let F := m.symm.toMonoidHom.comp (f.codRestrict _ h)
  refine ⟨F, fun x => ?_⟩
  exact congrArg Subtype.val (m.apply_symm_apply ((f.codRestrict _ h) x))

variable [Fintype Y] [DecidableEq Y]

def diagPerm (Y : Type) [Fintype Y] [DecidableEq Y] : Perm Y →* Next Y where
  toFun p := ⟨prodCongrRight (fun _ : J => p), by
    rw [mem_alternatingGroup, sign_prodCongrRight, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]; exact unit_even _ _ (by decide)⟩
  map_one' := by apply Subtype.ext; apply Perm.ext; intro z; rfl
  map_mul' _ _ := by apply Subtype.ext; apply Perm.ext; intro z; rfl

omit [Group Y] in
lemma diagPerm_apply (p : Perm Y) (i : J) (y : Y) :
    (diagPerm Y p).val (i,y) = (i,p y) := rfl

omit [Group Y] in
lemma diagPerm_inj : Function.Injective (diagPerm Y) := by
  intro p q h
  exact Perm.ext fun x => congrArg (fun z : Next Y => (z.val (0,x)).2) h

lemma two_conj [Finite X] {f g : X →* Y}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ z : Next Y, ∀ x, z * reg Y (f x) = reg Y (g x) * z := by
  obtain ⟨r,hr⟩ := reg_conj hf hg
  refine ⟨diagPerm Y r,fun x => ?_⟩
  apply Subtype.ext
  apply Perm.ext
  rintro ⟨j,y⟩
  change (j,r (f x*y)) = (j,g x*r y)
  rw [hr]

end
end EW
