module

public import EW.Group
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section
open scoped Classical

variable {X I A : Type} [Group X] [Fintype X] [Fintype I] [Fintype A]

lemma choose_columns (D : Subgroup X) (u : I → X) (hu : Function.Injective u)
    (ht : Fintype.card I * (Nat.card D + Fintype.card I * Fintype.card A) < Fintype.card X) :
    ∃ y : A → X, Function.Injective (fun w : I × A => u w.1 * y w.2) ∧
      ∀ i a, u i * y a ∉ D := by
  have hh (s : Finset A) : ∃ y : A → X,
      (∀ a ∈ s, ∀ b ∈ s, ∀ i j, u i * y a = u j * y b → a = b) ∧
      (∀ a ∈ s, ∀ i, u i * y a ∉ D) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 1,by simp⟩
    | @insert a s ha ih =>
      obtain ⟨y,h1,h2⟩ := ih
      let F : I × (D ⊕ I × A) → X := fun w =>
        (u w.1)⁻¹ * Sum.elim Subtype.val (fun z => u z.1 * y z.2) w.2
      have hn : ¬ Function.Surjective F := by
        intro he
        apply ht.not_ge
        simpa only [Fintype.card_prod,Fintype.card_sum,Nat.card_eq_fintype_card] using
          Fintype.card_le_of_surjective F he
      obtain ⟨z,hz⟩ : ∃ z, ∀ v, F v ≠ z := by simpa [Function.Surjective] using hn
      have h3 (i j : I) (b : A) : u i * z ≠ u j * y b := by
        intro he
        exact hz (i,.inr (j,b)) (by change (u i)⁻¹ * (u j * y b) = z; rw [← he,inv_mul_cancel_left])
      let Y := Function.update y a z
      have hY (x : A) (hx : x ∈ s) : Y x = y x := Function.update_of_ne
        (fun h : x = a => ha (h ▸ hx)) z y
      have hYa : Y a = z := Function.update_self _ _ _
      refine ⟨Y,?_,?_⟩
      · intro b hb c hc i j he
        rcases Finset.mem_insert.mp hb with rfl | hb' <;>
          rcases Finset.mem_insert.mp hc with rfl | hc'
        · rfl
        · rw [hYa,hY _ hc'] at he
          exact (h3 i j _ he).elim
        · rw [hY _ hb',hYa] at he
          exact (h3 j i _ he.symm).elim
        · rw [hY _ hb',hY _ hc'] at he
          exact h1 _ hb' _ hc' i j he
      · intro b hb i
        rcases Finset.mem_insert.mp hb with rfl | hb
        · rw [hYa]
          intro hd
          exact hz (i,.inl ⟨u i * z,hd⟩) (by change (u i)⁻¹ * (u i * z) = z; rw [inv_mul_cancel_left])
        · rw [hY _ hb]
          exact h2 b hb i
  obtain ⟨y,h1,h2⟩ := hh Finset.univ
  simp only [Finset.mem_univ,forall_const] at h1 h2
  refine ⟨y,?_,fun i a => h2 a i⟩
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  have h' := h1 a b i j h
  subst b
  exact Prod.ext (hu (mul_right_cancel h)) rfl

lemma size_bound {u v d x : ℕ} (hd : 0 < d) (hu : u * (1+u*v) < x) :
    u * (d+u*v) < x*d := by
  calc
    u * (d+u*v) ≤ u * ((1+u*v)*d) := by
      apply Nat.mul_le_mul_left
      rw [add_mul,one_mul]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hd) _
    _ < x*d := by rw [← mul_assoc]; exact Nat.mul_lt_mul_of_pos_right hu hd

end
end EW
