module

public import EW.Sheets

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
open Equiv Equiv.Perm Subgroup

lemma unit_even (z : ℤˣ) (n : ℕ) (hn : Even n) : z ^ n = 1 := by
  obtain ⟨k, rfl⟩ := hn
  rw [← two_mul, pow_mul, Int.units_sq, one_pow]

variable {L : Type} [Group L] [Fintype L] [DecidableEq L]

def reg (L : Type) [Group L] [Fintype L] [DecidableEq L] : L →* Next L where
  toFun x := ⟨prodCongrRight (fun _ : J => Equiv.mulLeft x), by
    rw [mem_alternatingGroup, sign_prodCongrRight]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact unit_even _ _ (by decide)⟩
  map_one' := by
    apply Subtype.ext
    apply Perm.ext
    rintro ⟨j,x⟩
    change (j, 1 * x) = (j, x)
    rw [one_mul]
  map_mul' x y := by
    apply Subtype.ext
    apply Perm.ext
    rintro ⟨j,t⟩
    change (j, x*y*t) = (j, x*(y*t))
    rw [mul_assoc]

@[simp] lemma reg_apply (x : L) (j : J) (y : L) :
    (reg L x).val (j,y) = (j,x*y) := rfl

lemma reg_inj (L : Type) [Group L] [Fintype L] [DecidableEq L] :
    Function.Injective (reg L) := by
  intro x y he
  have h := congrArg (fun z : Next L => z.val (0,1)) he
  simpa using h

def deck (L : Type) [Group L] [Fintype L] [DecidableEq L] : Subgroup (Next L) where
  carrier := {d | (∀ z, (d.val z).1 = z.1) ∧
    ∃ a : L, ∀ j : J, j ≠ 3 → ∀ x : L, d.val (j,x) = (j,a*x)}
  one_mem' := ⟨fun _ => rfl, 1, fun j _ x => by simp⟩
  mul_mem' := by
    rintro a b ⟨ha,u,hu⟩ ⟨hb,v,hv⟩
    exact ⟨fun z => (ha _).trans (hb z), u*v, fun j hj x => by
      change a.val (b.val (j,x)) = _
      rw [hv j hj, hu j hj, mul_assoc]⟩
  inv_mem' := by
    rintro a ⟨ha,u,hu⟩
    constructor
    · intro z
      have h := ha (a.val⁻¹ z)
      rw [← Perm.mul_apply, mul_inv_cancel, one_apply] at h
      exact h.symm
    · refine ⟨u⁻¹, fun j hj x => ?_⟩
      change a.val⁻¹ (j,x) = _
      rw [Perm.inv_eq_iff_eq, hu j hj, mul_inv_cancel_left]

lemma reg_deck (x : L) : reg L x ∈ deck L := ⟨fun _ => rfl, x, fun _ _ _ => rfl⟩

lemma deck_fst {d : Next L} (hd : d ∈ deck L) (x : J × L) : (d.val x).1 = x.1 :=
  hd.1 x

lemma deck_of_last {d : Next L} (hd : ∀ j : J, j ≠ 3 → ∀ x : L, d.val (j,x) = (j,x)) :
    d ∈ deck L := by
  refine ⟨?_, 1, fun j hj x => by rw [hd j hj, one_mul]⟩
  rintro ⟨j,x⟩
  by_cases hj : j = 3
  · by_contra h
    change (d.val (j,x)).1 ≠ j at h
    have hh := hd _ (h.trans_eq hj) (d.val (j,x)).2
    exact h (congrArg Prod.fst (d.val.injective hh))
  · rw [hd _ hj]

def partialReg (a : L) : Next L :=
  ⟨prodCongrRight (fun j : J => if j.val < 2 then Equiv.mulLeft a else 1), by
    rw [mem_alternatingGroup, sign_prodCongrRight]
    simp [J, Fin.prod_univ_succ, Int.units_mul_self]⟩

lemma deck_size : Fintype.card L * Nat.card (deck L) ≤ Fintype.card (Next L) := by
  classical
  let f : L × deck L → Next L := fun (x,d) => partialReg x * d.val
  have hf : Function.Injective f := by
    rintro ⟨a,d⟩ ⟨b,e⟩ he
    obtain ⟨u,hu⟩ := d.property.2
    obtain ⟨v,hv⟩ := e.property.2
    have hw (j : J) := congrArg (fun q : Next L => q.val (j,1)) he
    have h' (j : J) (hj : j ≠ 3) :
        (if j.val < 2 then a*u else u) = (if j.val < 2 then b*v else v) := by
      have h := hw j
      change (partialReg a).val (d.val.val (j,1)) = (partialReg b).val (e.val.val (j,1)) at h
      rw [hu j hj, hv j hj, mul_one, mul_one] at h
      by_cases hjt : j.val < 2 <;>
        simpa only [partialReg, prodCongrRight_apply, hjt, ↓reduceIte] using! congrArg Prod.snd h
    have huv : u = v := by simpa using h' 2 (by decide)
    have hab : a = b := by simpa [huv] using h' 0 (by decide)
    subst b
    change partialReg a * d.val = partialReg a * e.val at he
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel he))
  simpa [Nat.card_eq_fintype_card] using Fintype.card_le_of_injective f hf

lemma next_big : Fintype.card L * Fintype.card L ≤ Fintype.card (Next L) := by
  classical
  have hh : Fintype.card L ≤ Nat.card (deck L) := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective (fun a => (⟨reg L a, reg_deck a⟩ : deck L))
      fun _ _ h => reg_inj _ (congrArg Subtype.val h)
  exact (Nat.mul_le_mul_left _ hh).trans deck_size

lemma deck_even (he : Even (Fintype.card L)) : Even (Nat.card (deck L)) := by
  classical
  let hh : L →* deck L := (reg L).codRestrict (deck L) reg_deck
  have hi : Function.Injective hh := fun _ _ h => reg_inj _ (congrArg Subtype.val h)
  have hc := hh.range.card_subgroup_dvd_card
  rw [← Nat.card_congr (MonoidHom.ofInjective hi).toEquiv, Nat.card_eq_fintype_card (α := L)] at hc
  exact even_iff_two_dvd.mpr ((even_iff_two_dvd.mp he).trans hc)

lemma next_even (he : Even (Fintype.card L)) : Even (Fintype.card (Next L)) := by
  rw [← Nat.card_eq_fintype_card]
  exact even_iff_two_dvd.mpr ((even_iff_two_dvd.mp (deck_even he)).trans
    (deck L).card_subgroup_dvd_card)

end EW
