module

public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.Tactic.Group

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
open Equiv Equiv.Perm Subgroup

variable {X : Type*} [DecidableEq X]

def tri (a b c : X) : Perm X := swap a b * swap b c

variable {a b c d e : X}

lemma tri_rot (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    tri a b c = tri b c a := by
  ext x
  simp only [tri, Perm.mul_apply, swap_apply_def]
  grind

lemma tri_inv (a b c : X) : (tri a b c)⁻¹ = tri c b a := by
  simp only [tri, mul_inv_rev, swap_inv, swap_comm c b, swap_comm b a]

lemma tri_swap (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (tri a b c)⁻¹ = tri a c b := by
  rw [tri_inv, tri_rot hbc.symm hac.symm hab.symm, tri_rot hab.symm hbc hac]

lemma tri_conj (p : Perm X) (a b c : X) :
    p * tri a b c * p⁻¹ = tri (p a) (p b) (p c) := by
  unfold tri
  rw [← mul_assoc, mul_swap_eq_swap_mul p a b, mul_assoc (swap (p a) (p b)) p,
    mul_swap_eq_swap_mul p b c, ← mul_assoc, mul_inv_cancel_right]

lemma tri_fst (hab : a ≠ b) (hac : a ≠ c) : tri a b c a = b := by
  simp [tri, swap_apply_of_ne_of_ne hab hac]

lemma tri_snd (hac : a ≠ c) (hbc : b ≠ c) : tri a b c b = c := by
  simp [tri, swap_apply_of_ne_of_ne hac.symm hbc.symm]

lemma tri_thd (a b c : X) : tri a b c c = a := by simp [tri]

lemma tri_fix (ha : d ≠ a) (hb : d ≠ b) (hc : d ≠ c) : tri a b c d = d := by
  simp [tri, swap_apply_of_ne_of_ne ha hb, swap_apply_of_ne_of_ne hb hc]

lemma tri_mem_alt [Fintype X] (hab : a ≠ b) (hbc : b ≠ c) :
    tri a b c ∈ alternatingGroup X := by
  simp [tri, mem_alternatingGroup, sign_swap hab, sign_swap hbc]

def Link (M : Subgroup (Perm X)) (a b : X) : Prop :=
  a = b ∨ ∃ c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ tri a b c ∈ M

namespace Link
variable {M : Subgroup (Perm X)}

@[refl] lemma refl (a : X) : Link M a a := Or.inl rfl

lemma of_tri (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ht : tri a b c ∈ M) :
    Link M a b := Or.inr ⟨c, hab, hac, hbc, ht⟩

@[symm] lemma symm (h : Link M a b) : Link M b a := by
  rcases h with h | ⟨c, hab, hac, hbc, ht⟩
  · exact Or.inl h.symm
  · apply of_tri hab.symm hbc hac
    rw [← tri_rot hbc.symm hac.symm hab.symm, ← tri_inv]
    exact M.inv_mem ht

lemma act (h : Link M a b) (f : Perm X)
    (hf : ∀ p ∈ M, f * p * f⁻¹ ∈ M) : Link M (f a) (f b) := by
  rcases h with rfl | ⟨c, hab, hac, hbc, ht⟩
  · exact refl _
  · apply of_tri (f.injective.ne hab) (f.injective.ne hac) (f.injective.ne hbc)
    rw [← tri_conj]
    exact hf _ ht

lemma fork (h1 : Link M a b) (h2 : Link M a c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : tri a b c ∈ M := by
  obtain ⟨d, _, had, hbd, hp⟩ := h1.resolve_left hab
  obtain ⟨e, _, hae, hce, hq⟩ := h2.resolve_left hac
  by_cases hdc : d = c
  · exact hdc ▸ hp
  by_cases heb : e = b
  · subst e
    rw [← tri_swap hac hab hbc.symm]
    exact M.inv_mem hq
  have hh := M.mul_mem (M.mul_mem hp hq) (M.inv_mem hp)
  rw [tri_conj, tri_fst hab had, tri_fix hac.symm hbc.symm (Ne.symm hdc)] at hh
  by_cases hde : d = e
  · subst e
    rw [tri_thd, ← tri_rot hab hac hbc] at hh
    exact hh
  · rw [tri_fix hae.symm heb (Ne.symm hde)] at hh
    have hh' := M.mul_mem hq (M.inv_mem hh)
    rw [tri, tri, mul_inv_rev, ← mul_assoc, mul_inv_cancel_right, swap_inv,
        swap_comm b c] at hh'
    rw [← tri_swap hac hab hbc.symm]
    exact M.inv_mem hh'

@[trans] lemma trans (h1 : Link M a b) (h2 : Link M b c) : Link M a c := by
  by_cases hab : a = b
  · exact hab.symm ▸ h2
  by_cases hac : a = c
  · exact Or.inl hac
  by_cases hbc : b = c
  · exact hbc ▸ h1
  have ht := fork h1.symm h2 (Ne.symm hab) hbc hac
  rw [tri_rot (Ne.symm hab) hbc hac] at ht
  exact of_tri hac hab (Ne.symm hbc) ht

lemma alt_le [Fintype X] (h : ∀ a b, Link M a b) : alternatingGroup X ≤ M := by
  rw [← closure_three_cycles_eq_alternating, Subgroup.closure_le]
  intro p hp
  change p.IsThreeCycle at hp
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (hp.card_supportFinset ▸ by decide : 0 < p.supportFinset.card)
  have he := hp.eq_swap_mul_swap_iff_mem_supportFinset.mpr hx
  have hd := hp.nodup_iff_mem_supportFinset.mpr hx
  rw [he]
  exact fork (h x (p x)) (h x (p (p x))) (by grind) (by grind) (by grind)

end Link

end EW
