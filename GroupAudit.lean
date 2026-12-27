import EW.NoGrowth

set_option autoImplicit false
set_option warningAsError true

open scoped Pointwise

/-- The noncommutative group-theory part of the construction. -/
theorem exponential_elementary_shift :
    ∃ (H : Type) (_ : Group H) (a : MulAut H),
      let G := SemidirectProduct H (Multiplicative ℤ) (zpowersHom (MulAut H) a)
      (∀ s : Set H, s.Finite → Finite (Subgroup.closure s)) ∧
      (∀ s : Set H, s.Finite → ∃ z : H, ∀ x ∈ s, a x = z*x*z⁻¹) ∧
      Group.FG G ∧
      (∀ C : ∀ X : Type, [Group X] → Prop,
        (∀ X : Type, ∀ [Group X] [Finite X], C X) →
        (∀ X : Type, ∀ [Group X], (∀ x y : X, x*y = y*x) → C X) →
        (∀ X : Type, ∀ [Group X], ∀ I : Type, ∀ U : I → Subgroup X,
          Directed (· ≤ ·) U → (∀ x, ∃ i, x ∈ U i) → (∀ i, C (U i)) → C X) →
        (∀ X Y Z : Type, ∀ [Group X] [Group Y] [Group Z],
          ∀ i : X →* Y, ∀ q : Y →* Z, Function.Injective i → Function.Surjective q →
            i.range = q.ker → C X → C Z → C Y) → C G) ∧
      ∃ S : Set G, S.Finite ∧ Subgroup.closure S = ⊤ ∧
        (∀ n : ℕ, 2^n ≤ (S^n).ncard) ∧
        (∀ C d : ℕ, ∃ n : ℕ, C * (n+1)^d < (S^n).ncard) := by
  refine ⟨EW.Stage.H, inferInstance, EW.Stage.α, EW.Stage.locallyFinite, ?_,
    EW.Stage.fg, EW.Stage.elementary, EW.Stage.S, EW.Stage.S_fin, EW.Stage.S_gen,
    EW.Stage.growth, EW.Stage.no_polynomial⟩
  intro s hs
  have : Finite s := Set.finite_coe_iff.mpr hs
  obtain ⟨z,hz⟩ := EW.Stage.local_conj (Subtype.val : s → EW.Stage.H)
  exact ⟨z,fun x hx => hz ⟨x,hx⟩⟩

#print axioms exponential_elementary_shift
