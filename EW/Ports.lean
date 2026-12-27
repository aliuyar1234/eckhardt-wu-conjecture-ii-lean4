module

public import EW.Rotation

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
open Equiv Equiv.Perm Subgroup

abbrev Port := Fin 10

def mate : Port → Port
  | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5
  | 5 => 4 | 6 => 7 | 7 => 6 | 8 => 9 | _ => 8

theorem mate_twice : ∀ i, mate (mate i) = i := by decide
theorem mate_ne : ∀ i, mate i ≠ i := by decide

def matchPair : Perm Port := ⟨mate,mate,mate_twice,mate_twice⟩

def row : Port → J
  | 5 => 1 | 7 => 2 | 9 => 3 | _ => 0

def tag : Port → Perm J
  | 2 | 3 => rot
  | 4 => swap 0 1
  | 6 => swap 0 2
  | 8 => swap 0 3
  | _ => 1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
theorem same_tag : ∀ i j : Port, row i = row j → (∀ u, tag i u = tag j u) →
    i = j ∨ i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 ∨ i = 2 ∧ j = 3 ∨ i = 3 ∧ j = 2 := by
  decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
theorem turn_tag : ∀ i j : Port, row i = row j → (∀ u, tag i u = rot (tag j u)) →
    (i = 2 ∨ i = 3) ∧ (j = 0 ∨ j = 1) := by
  decide

theorem free_tag : ∀ i : Port, (∀ u, tag i u = rot (rot u)) → False := by decide

theorem last_tag : ∀ i : Port, row i = 3 → i = 9 := by decide

variable {L : Type} [Group L] [Fintype L] [DecidableEq L]

def arm (he : Even (Fintype.card L)) (b c g : Next L) : Port → Next L
  | 1 => b
  | 2 => g
  | 3 => g*c
  | 4 => moveSheets he (swap 0 1)
  | 6 => moveSheets he (swap 0 2)
  | 8 => moveSheets he (swap 0 3)
  | _ => 1

structure Device (L : Type) [Group L] [Fintype L] [DecidableEq L] where
  he : Even (Fintype.card L)
  b : Next L
  c : Next L
  g : Next L
  good : GoodPair b c
  turn : Turns g

namespace Device
variable (A : Device L)

def armAt (i : Port) := arm A.he A.b A.c A.g i

def node (a : deck L) (i : Port) : J × Next L := (row i, a.val * A.armAt i)

lemma tag_spec (j : J) : ∃ x : L, ∀ (a : deck L) (i : Port),
    ((A.node a i).2.val (j,x)).1 = tag i j := by
  obtain ⟨x,hb,hc⟩ := A.good.2.1 j
  refine ⟨x, fun a i => ?_⟩
  change (a.val.val ((A.armAt i).val (j,x))).1 = _
  rw [deck_fst a.property]
  fin_cases i <;> simp [armAt, arm, tag, A.turn.1, hb, hc]

lemma node_inj {a d : deck L} {i j : Port} (h : A.node a i = A.node d j) :
    a = d ∧ i = j := by
  have hh : a.val * A.armAt i = d.val * A.armAt j := congrArg Prod.snd h
  have ht := same_tag i j (congrArg Prod.fst h) (fun u => by
    obtain ⟨x,hx⟩ := A.tag_spec u
    rw [← hx a i, h, hx])
  have hb (a d : deck L) (hd : a.val = d.val * A.b) : False := by
    obtain ⟨z,hz,_⟩ := A.good.2.2.1
    have hu := deck_fst a.property z
    rw [hd, Subgroup.coe_mul, Perm.mul_apply, deck_fst d.property] at hu
    exact hz hu
  have hc (a d : deck L) (hd : a.val * A.g = d.val * (A.g * A.c)) : False := by
    obtain ⟨z,hz⟩ := A.good.2.2.2
    have hu := congrArg (fun q : Next L => (q.val z).1) hd
    simp only [Subgroup.coe_mul, Perm.mul_apply, deck_fst a.property,
      deck_fst d.property, A.turn.1] at hu
    exact hz (rot.injective hu.symm)
  rcases ht with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨Subtype.ext (mul_right_cancel hh), rfl⟩
  · exact (hb a d (by simpa [armAt,arm] using hh)).elim
  · exact (hb d a (by simpa [armAt,arm] using hh.symm)).elim
  · exact (hc a d hh).elim
  · exact (hc d a hh.symm).elim

lemma node_meet {a d : deck L} {i j : Port}
    (h : A.node a i = (reg (Next L) A.g).val (A.node d j)) :
    A.node a i = (0,A.g) := by
  have ht := turn_tag i j (congrArg Prod.fst h) (fun u => by
    obtain ⟨x,hx⟩ := A.tag_spec u
    rw [← hx a i, h, ← hx d j]
    change (A.g.val ((A.node d j).2.val (u,x))).1 = _
    rw [A.turn.1])
  have hh : a.val * A.armAt i = A.g * (d.val * A.armAt j) := congrArg Prod.snd h
  have hu (z : J × L) := congrArg (fun q : Next L => (q.val z).1) hh
  rcases ht with ⟨hi,hj⟩
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · change a.val * A.g = A.g * (d.val * 1) at hh
    rw [mul_one] at hh
    have hd := A.turn.2 _ a.property _ d.property hh
    rw [hd, mul_one] at hh
    exact Prod.ext rfl hh
  · obtain ⟨z,hz,_⟩ := A.good.2.2.1
    have hu' := hu z
    simp only [armAt, arm, Subgroup.coe_mul, Perm.mul_apply, deck_fst a.property,
      deck_fst d.property, A.turn.1] at hu'
    exact (hz (rot.injective hu'.symm)).elim
  · obtain ⟨z,hz⟩ := A.good.2.2.2
    have hu' := hu z
    simp only [armAt, arm, Subgroup.coe_mul, Perm.mul_apply, deck_fst a.property,
      deck_fst d.property, A.turn.1, Subgroup.coe_one, one_apply] at hu'
    exact (hz (rot.injective hu')).elim
  · obtain ⟨z,hz,hc⟩ := A.good.2.2.1
    have hu' := hu z
    simp only [armAt, arm, Subgroup.coe_mul, Perm.mul_apply, deck_fst a.property,
      deck_fst d.property, A.turn.1] at hu'
    exact (hz ((rot.injective hu'.symm).trans hc)).elim

lemma node_spare (a : deck L) (i : Port) :
    A.node a i ≠ (0,A.g*A.g) := by
  intro h
  apply free_tag i
  intro u
  obtain ⟨x,hx⟩ := A.tag_spec u
  rw [← hx a i, h]
  change (A.g.val (A.g.val (u,x))).1 = _
  rw [A.turn.1, A.turn.1]

end Device
end EW
