module

public import EW.Swaps

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
open Equiv Equiv.Perm Subgroup
noncomputable section

lemma Link.translate {X : Type} [DecidableEq X] {M : Subgroup (Perm X)}
    {x y : X} (h : Link M x y) {p : Perm X} (hp : p ∈ M) : Link M (p x) (p y) :=
  h.act p (fun _ hm => M.mul_mem (M.mul_mem hp hm) (M.inv_mem hp))

section
variable {B : Type} [Group B] [Fintype B] [DecidableEq B]
variable (M : Subgroup (Perm (J × B))) (hm : ∀ x : B, (reg B x).val ∈ M)

def reach (hm : ∀ x : B, (reg B x).val ∈ M) : Subgroup B where
  carrier := {x | Link M (0,1) (0,x)}
  one_mem' := Link.refl _
  mul_mem' := by
    intro x y hx hy
    have hh := hy.translate (hm x)
    rw [reg_apply,reg_apply,mul_one] at hh
    exact hx.trans hh
  inv_mem' := by
    intro x hx
    have hh := hx.translate (hm x⁻¹)
    rw [reg_apply, reg_apply, mul_one, inv_mul_cancel] at hh
    exact hh.symm

include hm in
lemma reach_all {x y : B} (hgen : ∀ N : Subgroup B, x ∈ N → y ∈ N → N = ⊤)
    (hx : x ≠ 1) (hy : y ≠ 1) (hxy : x ≠ y)
    (ht : tri ((0:J),(1:B)) (0,y) (0,x) ∈ M) :
    ∀ a b : B, Link M (0,a) (0,b) := by
  have ha : ((0:J),(1:B)) ≠ (0,y) := fun h => hy (congrArg Prod.snd h).symm
  have hb : ((0:J),(1:B)) ≠ (0,x) := fun h => hx (congrArg Prod.snd h).symm
  have hc : ((0:J),y) ≠ (0,x) := fun h => hxy (congrArg Prod.snd h).symm
  have hr : reach M hm = ⊤ := by
    apply hgen
    · apply Link.of_tri hb ha (Ne.symm hc)
      rw [← tri_swap ha hb hc]
      exact M.inv_mem ht
    · exact Link.of_tri ha hb hc ht
  have h (z : B) : Link M (0,1) (0,z) := show z ∈ reach M hm from hr.symm ▸ mem_top _
  exact fun a b => (h a).symm.trans (h b)
end

namespace Device
variable {L : Type} [Group L] [Fintype L] [DecidableEq L] (A : Device L)

lemma central_sheet (M : Subgroup (Perm (J × Next L)))
    (hm : ∀ x, (reg (Next L) x).val ∈ M)
    (hs : ∀ p ∈ M, A.switches.val * p * A.switches.val⁻¹ ∈ M) :
    ∀ a b : Next L, Link M (0,a) (0,b) := by
  have hb : A.b ≠ 1 := by
    obtain ⟨z,hz,_⟩ := A.good.2.2.1
    intro h
    exact hz (by rw [h]; rfl)
  have hc : A.c ≠ 1 := by
    obtain ⟨z,hz⟩ := A.good.2.2.2
    intro h
    exact hz (by rw [h]; rfl)
  have hbc : A.b ≠ A.c := by
    obtain ⟨z,hz,hc'⟩ := A.good.2.2.1
    intro h
    exact hz (h.symm ▸ hc')
  apply reach_all M hm A.good.1 hb hc hbc
  let l := (reg (Next L) A.g).val
  let p := A.switches.val
  have hl : l ∈ M := hm _
  have hp := hs l hl
  rw [A.inv_switches] at hp
  have htri : tri (0,A.g) (0,A.g * A.c) (0,A.g * A.b) ∈ M := by
    have hh := M.mul_mem (M.mul_mem hp (M.inv_mem hl)) (M.mul_mem hp (M.inv_mem hl))
    have he := A.overlapping
    dsimp only at he
    rw [← he]
    simpa only [l, mul_assoc] using hh
  have ht := M.mul_mem (M.mul_mem (hm A.g⁻¹) htri) (M.inv_mem (hm A.g⁻¹))
  rw [tri_conj, reg_apply, reg_apply, reg_apply, inv_mul_cancel, inv_mul_cancel_left,
    inv_mul_cancel_left] at ht
  exact ht

lemma connected (M : Subgroup (Perm (J × Next L)))
    (hm : ∀ x, (reg (Next L) x).val ∈ M)
    (hs : ∀ p ∈ M, A.switches.val * p * A.switches.val⁻¹ ∈ M) :
    alternatingGroup (J × Next L) ≤ M := by
  have h0 := A.central_sheet M hm hs
  have hf : A.switches.val (0,A.g*A.g) = (0,A.g*A.g) := by
    apply A.off_node
    rintro ⟨⟨a,i⟩,h⟩
    exact A.node_spare a i h
  have h1 (j : J) : Link M (0,1) (j,1) := by
    by_cases hj : j = 0
    · subst j
      exact Link.refl _
    obtain ⟨i,hi,hi'⟩ : ∃ i : Port, row i = 0 ∧ row (mate i) = j ∧ A.armAt (mate i) = 1 := by
      fin_cases j
      · exact (hj rfl).elim
      · exact ⟨4,rfl,rfl,rfl⟩
      · exact ⟨6,rfl,rfl,rfl⟩
      · exact ⟨8,rfl,rfl,rfl⟩
    have ht := (h0 (A.g*A.g) (A.armAt i)).act A.switches.val hs
    have hn : A.node 1 i = (0,A.armAt i) := by simp [node,hi]
    rw [hf, ← hn, at_node] at ht
    have he : A.node 1 (mate i) = (j,1) := by simp [node,hi'.1,hi'.2]
    rw [he] at ht
    exact (h0 1 _).trans ht
  have hu (z : J × Next L) : Link M (0,1) z := by
    obtain ⟨j,x⟩ := z
    have ht := (h1 j).translate (hm x)
    rw [reg_apply,reg_apply,mul_one] at ht
    exact (h0 1 x).trans ht
  exact Link.alt_le fun a b => (hu a).symm.trans (hu b)

lemma generate (N : Subgroup (Next (Next L)))
    (h1 : ∀ x, reg (Next L) x ∈ N)
    (h2 : ∀ x, A.switches * reg (Next L) x * A.switches⁻¹ ∈ N) : N = ⊤ := by
  let S := N.map (alternatingGroup (J × Next L)).subtype
  let p := A.switches.val
  let M := S ⊓ S.comap (MulAut.conj p).toMonoidHom
  have hm (x : Next L) : (reg (Next L) x).val ∈ M :=
    ⟨⟨_,h1 _,rfl⟩, ⟨_, h2 _,rfl⟩⟩
  have hs (q : Perm (J × Next L)) (hq : q ∈ M) : p*q*p⁻¹ ∈ M := by
    refine ⟨hq.2, ?_⟩
    change p * (p*q*p⁻¹) * p⁻¹ ∈ S
    have hp : p⁻¹ = p := A.inv_switches
    have hpp : p * p = 1 := Perm.ext A.involutive
    rw [hp, ← mul_assoc, ← mul_assoc, hpp, one_mul, mul_assoc, hpp, mul_one]
    exact hq.1
  exact altTop N ((A.connected M hm hs).trans inf_le_left)

end Device
end
end EW
