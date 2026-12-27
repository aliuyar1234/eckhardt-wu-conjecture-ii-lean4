module

public import EW.Ports

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
open Equiv Equiv.Perm Subgroup
noncomputable section
open scoped Classical

lemma singleMeet {X : Type} [DecidableEq X] (p q : Perm X) (a : X)
    (hp : Function.Involutive p) (hq : Function.Involutive q)
    (hu : p a ≠ a) (hv : q a ≠ a) (hm : ∀ x, p x ≠ x → q x ≠ x → x = a) :
    p * q * p * q = tri a (p a) (q a) := by
  have pq : p (q a) = q a := by
    by_contra h
    exact hv (hm _ h (by rw [hq]; exact hv.symm))
  have qp : q (p a) = p a := by
    by_contra h
    exact hu (hm _ (by rw [hp]; exact hu.symm) h)
  have he : p a ≠ q a := fun h => hv (by rw [← h] at pq; rw [← h, ← pq, hp])
  apply Perm.ext
  intro x
  simp only [Perm.mul_apply]
  by_cases h : x = a
  · rw [h, pq, hq, tri_fst hu.symm hv.symm]
  by_cases hx : x = p a
  · rw [hx, qp, hp, pq, tri_snd hv.symm he]
  by_cases hy : x = q a
  · rw [hy, hq, qp, hp, tri_thd]
  rw [tri_fix h hx hy]
  by_cases hxq : q x = x
  · rw [hxq]
    by_cases hxp : p x = x
    · rw [hxp, hxq, hxp]
    have hqp : q (p x) = p x := by
      by_contra hh
      have hh' := hm _ (by rw [hp]; exact Ne.symm hxp) hh
      exact hx (by rw [← hh',hp])
    rw [hqp, hp]
  · have hpq : p (q x) = q x := by
      by_contra hh
      have hh' := hm _ hh (by rw [hq]; exact Ne.symm hxq)
      exact hy (by rw [← hh', hq])
    have hxp : p x = x := by
      by_contra hh
      exact h (hm x hh hxq)
    rw [hpq,hq,hxp]

namespace Device
variable {L : Type} [Group L] [Fintype L] [DecidableEq L] (A : Device L)

def nodeEmb : deck L × Port ↪ J × Next L where
  toFun p := A.node p.1 p.2
  inj' _ _ h := Prod.ext (A.node_inj h).1 (A.node_inj h).2

lemma prod_even (Y : Type) [Fintype Y] [DecidableEq Y] (he : Even (Nat.card Y))
    (inst : Fintype (Y × Port)) (de : DecidableEq (Y × Port)) :
    @Perm.sign (Y × Port) de inst (prodCongrRight (fun _ : Y => matchPair)) = 1 := by
  have hi : inst = instFintypeProd Y Port := Subsingleton.elim _ _
  subst inst
  have hd : de = instDecidableEqProd := Subsingleton.elim _ _
  subst de
  rw [sign_prodCongrRight (fun _ : Y => matchPair), Finset.prod_const, Finset.card_univ]
  exact unit_even _ _ (by simpa only [Nat.card_eq_fintype_card] using he)

def switches : Next (Next L) :=
  ⟨Perm.extendDomain (prodCongrRight (fun _ : deck L => matchPair)) A.nodeEmb.toEquivRange, by
    rw [mem_alternatingGroup, sign_extendDomain]
    exact prod_even (deck L) (deck_even A.he) _ _⟩

lemma at_node (a : deck L) (i : Port) :
    A.switches.val (A.node a i) = A.node a (mate i) := by
  let f := A.nodeEmb.toEquivRange
  let p : Perm (deck L × Port) := prodCongrRight (fun _ => matchPair)
  change (p.extendDomain f) (f (a,i)).val = (f (p (a,i))).val
  rw [extendDomain_apply_subtype _ _ (f (a,i)).property, Subtype.coe_eta, f.symm_apply_apply]

lemma off_node {x : J × Next L} (h : x ∉ Set.range A.nodeEmb) : A.switches.val x = x :=
  extendDomain_apply_not_subtype _ _ h

lemma of_moved {x : J × Next L} (h : A.switches.val x ≠ x) :
    ∃ a : deck L, ∃ i : Port, A.node a i = x := by
  obtain ⟨⟨a,i⟩,he⟩ := Classical.byContradiction (fun hh => h (A.off_node hh))
  exact ⟨a,i,he⟩

lemma last_fixed {x : Next L} (hx : x ∉ deck L) :
    A.switches.val (3,x) = (3,x) := by
  by_contra h
  obtain ⟨a,i,hi⟩ := A.of_moved h
  have h9 := last_tag i (congrArg Prod.fst hi)
  subst i
  have hh : a.val = x := by simpa [node, armAt, arm] using congrArg Prod.snd hi
  exact hx (hh ▸ a.property)

lemma involutive : Function.Involutive A.switches.val := by
  intro x
  by_cases h : A.switches.val x = x
  · rw [h,h]
  obtain ⟨a,i,rfl⟩ := A.of_moved h
  rw [at_node, at_node, mate_twice]

lemma inv_switches : A.switches.val⁻¹ = A.switches.val := by
  apply Perm.ext
  intro x
  rw [Perm.inv_eq_iff_eq, A.involutive]

lemma act_node (a d : deck L) (i : Port) :
    (reg (Next L) a.val).val (A.node d i) = A.node (a*d) i := by
  simp [node, mul_assoc]

lemma central (x : Next L) (hx : x ∈ deck L) :
    Commute A.switches (reg (Next L) x) := by
  let a : deck L := ⟨x,hx⟩
  apply Subtype.ext
  apply Perm.ext
  intro y
  change A.switches.val ((reg (Next L) a.val).val y) = (reg (Next L) a.val).val (A.switches.val y)
  by_cases hy : y ∈ Set.range A.nodeEmb
  · obtain ⟨⟨d,i⟩,hd⟩ := hy
    change A.node d i = y at hd
    rw [← hd, act_node, at_node, at_node, act_node]
  · rw [A.off_node hy]
    apply A.off_node
    rintro ⟨⟨d,i⟩,hd⟩
    change A.node d i = _ at hd
    apply hy
    refine ⟨(a⁻¹*d,i), ?_⟩
    change A.node (a⁻¹*d) i = y
    apply (reg (Next L) a.val).val.injective
    rw [act_node, mul_inv_cancel_left, hd]

lemma special (a : Next L) (i : Port) (hr : row i = 0) (hh : A.armAt i = a) :
    A.node 1 i = (0,a) := by simp [node,hr,hh]

lemma overlapping :
    let p := A.switches.val
    let l := (reg (Next L) A.g).val
    let q := l*p*l⁻¹
    p * q * p * q = tri (0,A.g) (0,A.g*A.c) (0,A.g*A.b) := by
  intro p l q
  have h0 := A.special 1 0 rfl rfl
  have h1 := A.special A.b 1 rfl rfl
  have h2 := A.special A.g 2 rfl rfl
  have h3 := A.special (A.g * A.c) 3 rfl rfl
  have hp : p (0,A.g) = (0,A.g*A.c) := by rw [← h2,← h3]; exact A.at_node 1 2
  have hq : q (0,A.g) = (0,A.g*A.b) := by
    have hg : l⁻¹ (0,A.g) = (0,1) := by rw [Perm.inv_eq_iff_eq]; simp [l]
    have hh : p (0,1) = (0,A.b) := by rw [← h0,← h1]; exact A.at_node 1 0
    rw [show q = l*p*l⁻¹ from rfl, Perm.mul_apply, hg, Perm.mul_apply, hh]
    rfl
  have hpi : p (0,A.g) ≠ (0,A.g) := by
    rw [hp, ← h3, ← h2]
    exact fun h => absurd (A.node_inj h).2 (by decide)
  have hqi : q (0,A.g) ≠ (0,A.g) := by
    rw [hq]
    intro h
    have hbe : A.b = 1 := mul_left_cancel ((congrArg Prod.snd h).trans (mul_one A.g).symm)
    exact absurd (A.node_inj (h1.trans ((by rw [hbe] : ((0:J),A.b) = (0,1)).trans h0.symm))).2 (by decide)
  have hqq : Function.Involutive q := by
    intro x
    change l (p (l⁻¹ (l (p (l⁻¹ x))))) = x
    rw [← Perm.mul_apply l⁻¹ l, inv_mul_cancel, Perm.one_apply, A.involutive]
    simp
  have hm (x : J × Next L) (hm1 : p x ≠ x) (hm2 : q x ≠ x) : x = (0,A.g) := by
    obtain ⟨a,i,ha⟩ := A.of_moved hm1
    have hm3 : p (l⁻¹ x) ≠ l⁻¹ x := by
      intro hh
      apply hm2
      change l (p (l⁻¹ x)) = x
      rw [hh]
      simp
    obtain ⟨d,j,hd⟩ := A.of_moved hm3
    have e : A.node a i = l (A.node d j) := by rw [ha,hd]; simp
    exact ha.symm.trans (A.node_meet e)
  rw [singleMeet p q _ A.involutive hqq hpi hqi hm, hp, hq]

end Device
end
end EW
