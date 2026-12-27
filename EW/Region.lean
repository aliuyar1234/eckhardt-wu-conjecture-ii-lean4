module

public import EW.Intervals

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section
open Equiv Equiv.Perm
open scoped Classical

variable {P X A I : Type} [Group P] [Fintype P] [DecidableEq P]
  [Group X] [Fintype X] [DecidableEq X] [Group A] [Fintype A] [DecidableEq A]
  [Fintype I] [DecidableEq I]

structure Region (P X A I : Type) [Fintype P] where
  pos : P → I → A → X
  inj : Function.Injective (fun w : P × I × A => pos w.1 w.2.1 w.2.2)
  he : Even (Fintype.card P)

namespace Region
variable (R : Region P X A I)

def emb : P × I × A ↪ J × X where
  toFun w := (3,R.pos w.1 w.2.1 w.2.2)
  inj' _ _ h := R.inj (congrArg Prod.snd h)

def action (P I A : Type) [Group A] : (I → A) →* Perm (P × I × A) where
  toFun w := prodCongrRight (fun _ : P => prodCongrRight (fun i : I => Equiv.mulLeft (w i)))
  map_one' := by
    apply Perm.ext
    rintro ⟨p,i,a⟩
    change (p,i,(1:A)*a) = (p,i,a)
    rw [one_mul]
  map_mul' w v := by
    apply Perm.ext
    rintro ⟨p,i,a⟩
    change (p,i,w i*v i*a) = (p,i,w i*(v i*a))
    rw [mul_assoc]

omit [Group P] in
lemma sign_action (w : I → A) (ft : Fintype (P × I × A)) (de : DecidableEq (P × I × A))
    (he : Even (Fintype.card P)) :
    @Perm.sign _ de ft (action P I A w) = 1 := by
  have hh : ft = instFintypeProd P (I × A) := Subsingleton.elim _ _
  subst ft
  have hd : de = instDecidableEqProd := Subsingleton.elim _ _
  subst de
  change sign (prodCongrRight (fun _ : P => prodCongrRight (fun i : I => Equiv.mulLeft (w i)))) = 1
  rw [sign_prodCongrRight,Finset.prod_const, Finset.card_univ]
  exact unit_even _ _ he

def band : (I → A) →* Next X :=
  ((extendDomainHom R.emb.toEquivRange).comp (action P I A)).codRestrict _ (by
    intro w
    rw [mem_alternatingGroup, MonoidHom.comp_apply, extendDomainHom_apply, sign_extendDomain]
    exact sign_action w _ _ R.he)

omit [Group P] [Group X] in
lemma act (w : I → A) (p : P) (i : I) (a : A) :
    (R.band w).val (3,R.pos p i a) = (3,R.pos p i (w i * a)) :=
  extendDomain_apply_image (action P I A w) R.emb.toEquivRange (p,i,a)

omit [Group P] [Group X] in
lemma off (w : I → A) {x : J × X} (hx : x ∉ Set.range R.emb) : (R.band w).val x = x :=
  extendDomain_apply_not_subtype (action P I A w) R.emb.toEquivRange hx

omit [Group X] in
lemma inj_band : Function.Injective R.band := by
  intro w v hw
  funext i
  have h := congrArg (fun q : Next X => q.val (3,R.pos 1 i 1)) hw
  rw [R.act,R.act,mul_one,mul_one] at h
  have hh : ((1:P),i,w i) = (1,i,v i) := R.inj (congrArg Prod.snd h)
  exact congrArg (fun u => u.2.2) hh

omit [Group P] [Group X] in
lemma on_other (w : I → A) {j : J} (hj : j ≠ 3) (x : X) : (R.band w).val (j,x) = (j,x) :=
  R.off _ fun ⟨_,he⟩ => hj (congrArg Prod.fst he.symm)

omit [Group P] in
lemma on_deck (w : I → A) : R.band w ∈ deck X := deck_of_last fun _ hj => R.on_other w hj

lemma independence :
    Function.Injective (fun z : X × (I → A) => reg X z.1 * R.band z.2) := by
  rintro ⟨x,w⟩ ⟨y,v⟩ he
  dsimp only at he
  have h := congrArg (fun q : Next X => q.val (0,1)) he
  change (reg X x).val ((R.band w).val (0,1)) = (reg X y).val ((R.band v).val (0,1)) at h
  rw [R.on_other _ (by decide : (0:J) ≠ 3), R.on_other _ (by decide : (0:J) ≠ 3),
    reg_apply, reg_apply, mul_one, mul_one] at h
  have := show x = y from congrArg Prod.snd h
  subst y
  exact Prod.ext rfl (R.inj_band (mul_left_cancel he))

omit [Group P] [Group X] in
lemma off_single (i : I) (a : A) {x : J × X}
    (hx : ∀ p b, x ≠ (3,R.pos p i b)) :
    (R.band (Pi.mulSingle i a)).val x = x := by
  by_cases h : x ∈ Set.range R.emb
  · obtain ⟨⟨p,j,b⟩,rfl⟩ := h
    change (R.band _).val (3,R.pos p j b) = (3,R.pos p j b)
    have hji : j ≠ i := fun e => hx p b (by subst j; rfl)
    rw [R.act,Pi.mulSingle_eq_of_ne hji,one_mul]
  · exact R.off _ h

omit [Group P] [Group X] in
lemma transport (g : Next X) {i j : I}
    (hg : ∀ p a, g.val (3,R.pos p i a) = (3,R.pos p j a)) (a : A) :
    g * R.band (Pi.mulSingle i a) = R.band (Pi.mulSingle j a) * g := by
  apply Subtype.ext
  apply Perm.ext
  intro x
  change g.val ((R.band _).val x) = (R.band _).val (g.val x)
  by_cases h : ∃ p b, x = (3,R.pos p i b)
  · obtain ⟨p,b,rfl⟩ := h
    rw [R.act,hg,hg,R.act,Pi.mulSingle_apply,Pi.mulSingle_apply,ite_eq_left rfl,ite_eq_left rfl]
  · push Not at h
    rw [R.off_single _ _ h]
    exact (R.off_single _ _ (fun p b he => h p b (g.val.injective (he.trans (hg p b).symm)))).symm

lemma central {x : X} (hx : ∀ i, ∃ d : P, ∀ p a, x * R.pos p i a = R.pos (d*p) i a)
    (w : I → A) : Commute (reg X x) (R.band w) := by
  apply Subtype.ext
  apply Perm.ext
  intro y
  change (reg X x).val ((R.band w).val y) = (R.band w).val ((reg X x).val y)
  by_cases h : y ∈ Set.range R.emb
  · obtain ⟨⟨p,i,a⟩,rfl⟩ := h
    obtain ⟨d,hd⟩ := hx i
    change (reg X x).val ((R.band w).val (3,R.pos p i a)) =
      (R.band w).val ((reg X x).val (3,R.pos p i a))
    rw [R.act,reg_apply,reg_apply,hd,hd,R.act]
  · rw [R.off _ h]
    symm
    apply R.off
    rintro ⟨⟨p,i,a⟩,he⟩
    obtain ⟨d,hd⟩ := hx i
    apply h
    refine ⟨(d⁻¹*p,i,a), (reg X x).val.injective ?_⟩
    change (reg X x).val (3,R.pos (d⁻¹*p) i a) = _
    rw [reg_apply,hd,mul_inv_cancel_left]
    exact he

end Region
end
end EW
