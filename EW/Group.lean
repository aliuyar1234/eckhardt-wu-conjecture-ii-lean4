module

public import EW.Orbit
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.SemidirectProduct

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section
open Subgroup SemidirectProduct Multiplicative
open scoped Pointwise

abbrev Action {H : Type} [Group H] (α : MulAut H) := zpowersHom (MulAut H) α
abbrev Total {H : Type} [Group H] (α : MulAut H) := H ⋊[Action α] Multiplicative ℤ

variable {N : Type} [Group N] (f : MulAut N)

def generator : Total f := inr (ofAdd 1)

lemma inr_eq_zpow (m : Multiplicative ℤ) :
    (inr m : Total f) = generator f ^ m.toAdd := by
  rw [generator, ← map_zpow, ← ofAdd_zsmul]
  simp

lemma action_conj (x : N) : (inl (f x) : Total f) =
    generator f * inl x * (generator f)⁻¹ := by
  have he : Action f (ofAdd 1) = f := by simp [Action]
  have h := inl_aut (φ := Action f) (ofAdd 1) x
  rwa [he,map_inv] at h

lemma generator_acts (n : ℕ) (x : N) :
    generator f ^ n * inl x = inl ((f^n) x) * generator f ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, ih, pow_succ' f, MulAut.mul_apply, action_conj,
      ← mul_assoc, mul_assoc (generator f * _), mul_assoc, inv_mul_cancel_left, mul_assoc]

def LF (N : Type) [Group N] : Prop :=
  ∀ s : Set N, s.Finite → Finite (Subgroup.closure s)

lemma lf_of_capture (N : Type) [Group N]
    (h : ∀ {I : Type} [Finite I] (v : I → N), ∃ K : Subgroup N, Finite K ∧ ∀ i, v i ∈ K) :
    LF N := by
  intro s hs
  have : Finite s := Set.finite_coe_iff.mpr hs
  obtain ⟨K,hK,hv⟩ := h (Subtype.val : s → N)
  have incl : Subgroup.closure s ≤ K := (Subgroup.closure_le K).mpr fun x hx => hv ⟨x,hx⟩
  exact Finite.of_injective (Subgroup.inclusion incl) (Subgroup.inclusion_injective incl)

def Elementary (G : Type) [Group G] : Prop :=
  ∀ C : ∀ X : Type, [Group X] → Prop,
  (∀ X : Type, ∀ [Group X] [Finite X], C X) →
  (∀ X : Type, ∀ [Group X], (∀ x y : X, x*y = y*x) → C X) →
  (∀ X : Type, ∀ [Group X], ∀ I : Type, ∀ U : I → Subgroup X,
    Directed (· ≤ ·) U → (∀ x, ∃ i, x ∈ U i) → (∀ i, C (U i)) → C X) →
  (∀ X Y Z : Type, ∀ [Group X] [Group Y] [Group Z],
    ∀ a : X →* Y, ∀ b : Y →* Z, Function.Injective a → Function.Surjective b →
      a.range = b.ker → C X → C Z → C Y) → C G

lemma lf_elementary (h : LF N) : Elementary (Total f) := by
  intro C hfin hab hu hext
  apply hext N (Total f) (Multiplicative ℤ) inl rightHom inl_injective rightHom_surjective
    range_inl_eq_ker_rightHom
  · apply hu N {s : Set N // s.Finite} (fun s => Subgroup.closure s.val)
    · intro s t
      exact ⟨⟨s.val ∪ t.val, s.property.union t.property⟩,
        Subgroup.closure_mono Set.subset_union_left,Subgroup.closure_mono Set.subset_union_right⟩
    · intro x
      exact ⟨⟨{x},Set.finite_singleton _⟩, Subgroup.subset_closure (Set.mem_singleton x)⟩
    · intro s
      have := h s.val s.property
      exact hfin _
  · exact hab _ mul_comm

namespace Stage

abbrev G := Total α

theorem locallyFinite : LF H := by
  apply lf_of_capture
  intro I _ f
  obtain ⟨n,q,_,hq⟩ := capture f
  exact ⟨q.range,Set.finite_coe_iff.mpr (Set.finite_range q),hq⟩

theorem elementary : Elementary G := lf_elementary α locallyFinite

def S : Set G := insert (generator α) (Set.range fun b : B 0 => inl (j 0 b) * generator α)

lemma S_fin : S.Finite := (Set.finite_range _).insert _

lemma S_gen : Subgroup.closure S = ⊤ := by
  let P := Subgroup.closure S
  have ht : generator α ∈ P := Subgroup.subset_closure (Set.mem_insert _ _)
  have hu : P.comap inl = ⊤ := by
    apply orbit_generates
    · intro b
      have hh : inl (j 0 b) * generator α ∈ P := Subgroup.subset_closure (Or.inr ⟨b,rfl⟩)
      exact (P.mul_mem_cancel_right ht).mp hh
    · intro x
      rw [mem_comap,mem_comap,action_conj,P.mul_mem_cancel_right (P.inv_mem ht),
        P.mul_mem_cancel_left ht]
  apply eq_top_iff.mpr
  intro g _
  rw [← inl_left_mul_inr_right g, inr_eq_zpow]
  exact P.mul_mem (show g.left ∈ P.comap inl by rw [hu]; exact mem_top _)
    (P.zpow_mem ht _)

lemma fg : Group.FG G := Group.fg_iff.mpr ⟨S, S_gen,S_fin⟩

lemma word_subset (b : B 0) (n : ℕ) :
    (fun x => inl x * generator α ^ n) '' prefixes b n ⊆ S ^ n := by
  induction n with
  | zero =>
    rintro x ⟨y,hy,rfl⟩
    change y = 1 at hy
    dsimp only
    rw [hy, map_one, pow_zero, pow_zero, mul_one]
    rfl
  | succ n ih =>
    rintro x ⟨y,hy,rfl⟩
    rw [pow_succ, pow_succ]
    rw [prefixes_succ] at hy
    rcases hy with hy | ⟨z,hz,rfl⟩
    · exact Set.mem_mul.mpr ⟨_,ih ⟨y,hy,rfl⟩,generator α,Or.inl rfl,mul_assoc _ _ _⟩
    · refine Set.mem_mul.mpr ⟨_,ih ⟨z,hz,rfl⟩,_,Or.inr ⟨b,rfl⟩,?_⟩
      dsimp only
      rw [mul_assoc, ← mul_assoc (generator α ^ n), generator_acts, map_mul]
      simp only [mul_assoc]

theorem growth (n : ℕ) : 2^n ≤ (S^n).ncard := by
  obtain ⟨b,hb⟩ := escape
  have hi : Function.Injective (fun x : H => inl x * generator α ^ n) :=
    fun _ _ h => inl_injective (mul_right_cancel h)
  rw [← pref_card hb n, ← Set.ncard_image_of_injective _ hi]
  exact Set.ncard_le_ncard (word_subset b n) (finite_powers S_fin n)

end Stage
end
end EW
