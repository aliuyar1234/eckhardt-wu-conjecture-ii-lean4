module

public import EW.Base

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
open Equiv Equiv.Perm Subgroup

abbrev rot : Perm J := finRotate 4

variable {L : Type} [Group L] [Fintype L] [DecidableEq L]

theorem twist_exists (hL : 16 ≤ Fintype.card L) (he : Even (Fintype.card L)) :
    ∃ f : Perm L, f ∈ alternatingGroup L ∧ ∀ a : L, (∀ x, f (a*x) = a * f x) → a = 1 := by
  obtain ⟨h,hh⟩ := exists_prime_orderOf_dvd_card (G := L) 2 (even_iff_two_dvd.mp he)
  have hn : h ≠ 1 := by
    intro ht
    simp [ht] at hh
  have hs : h*h = 1 := by rw [← sq, ← hh, pow_orderOf_eq_one]
  obtain ⟨k,hk,hkh⟩ : ∃ k : L, k ≠ 1 ∧ k ≠ h := by
    by_contra! hnex
    have hu : (Finset.univ : Finset L) ⊆ {1, h} := by
      intro x _
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact or_iff_not_imp_left.mpr (hnex x)
    have hcard := Finset.card_le_card hu
    simp [Ne.symm hn] at hcard
    omega
  refine ⟨tri 1 h k, tri_mem_alt hn.symm hkh.symm, ?_⟩
  intro a ha
  have h1 := ha 1
  rw [mul_one, tri_fst hn.symm hk.symm] at h1
  by_cases hat : a = 1
  · exact hat
  by_cases hah : a = h
  · rw [hah, tri_snd hk.symm hkh.symm, hs] at h1
    exact (hk h1).elim
  by_cases hak : a = k
  · rw [hak, tri_thd] at h1
    exact (hkh (mul_right_cancel (h1.symm.trans hs.symm))).elim
  rw [tri_fix hat hah hak] at h1
  exact (hn (mul_left_cancel (h1.symm.trans (mul_one a).symm))).elim

def moveSheets (he : Even (Fintype.card L)) (r : Perm J) : Next L :=
  ⟨prodCongrLeft (fun _ : L => r), by
    rw [mem_alternatingGroup, sign_prodCongrLeft, Finset.prod_const, Finset.card_univ]
    exact unit_even _ _ he⟩

omit [Group L] in
@[simp] lemma moveSheets_apply (he : Even (Fintype.card L)) (r : Perm J) (j : J) (x : L) :
    (moveSheets he r).val (j,x) = (r j,x) := rfl

def turn (he : Even (Fintype.card L)) (f : Perm L) (hf : f ∈ alternatingGroup L) : Next L :=
  moveSheets he rot * (⟨prodCongrRight (fun j : J => if j = 0 then f else 1), by
    rw [mem_alternatingGroup, sign_prodCongrRight]
    apply Finset.prod_eq_one
    intro j _
    split
    · exact mem_alternatingGroup.mp hf
    · exact sign_one⟩ : Next L)

def Turns (g : Next L) : Prop :=
  (∀ a : J × L, (g.val a).1 = rot a.1) ∧
  ∀ d ∈ deck L, ∀ e ∈ deck L, d * g = g * e → e = 1

lemma turn_exists (hL : 16 ≤ Fintype.card L) (he : Even (Fintype.card L)) :
    ∃ g : Next L, Turns g := by
  obtain ⟨f,hf,hfix⟩ := twist_exists hL he
  let g := turn he f hf
  have hg (j : J) (x : L) : g.val (j,x) = (rot j,if j = 0 then f x else x) := by
    by_cases hj : j = 0 <;> simp only [g, turn, Subgroup.coe_mul, Perm.mul_apply,
      prodCongrRight_apply, hj, ↓reduceIte, moveSheets_apply, one_apply]
  refine ⟨g, fun x => congrArg Prod.fst (hg x.1 x.2), ?_⟩
  rintro d hd e he' h
  obtain ⟨a,ha⟩ := hd.2
  obtain ⟨b,hb⟩ := he'.2
  have hx (j : J) (x : L) := congrArg (fun y : Next L => y.val (j,x)) h
  have hh (j : J) (x : L) : d.val (g.val (j,x)) = g.val (e.val (j,x)) := hx j x
  have hab : a = b := by
    have h1 := hh 1 1
    rw [hg, hb 1 (by decide), hg, ha (rot 1) (by decide)] at h1
    simpa using h1
  subst a
  have hb1 : b = 1 := by
    apply hfix
    intro x
    have h0 := hh 0 x
    rw [hg, hb 0 (by decide), hg, ha (rot 0) (by decide)] at h0
    simpa using h0.symm
  subst b
  apply Subtype.ext
  apply Perm.ext
  rintro ⟨j,x⟩
  by_cases hj : j = 3
  · apply g.val.injective
    change g.val (e.val (j,x)) = g.val (j,x)
    rw [← hh, hg, ha (rot j) (by subst j; decide), one_mul]
  · rw [hb j hj, one_mul]
    rfl

end EW
