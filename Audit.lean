import EW

set_option autoImplicit false
set_option warningAsError true

open scoped Pointwise CStarAlgebra
universe u v

/-- A negative answer to Eckhardt–Wu Conjecture II.
The concrete regular completion is universal. It and every full realization
have contractive completely positive two-colour approximations. -/
theorem eckhardt_wu_counterexample :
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
      (∃ S : Set G, S.Finite ∧ Subgroup.closure S = ⊤ ∧
        ∀ n : ℕ, 2^n ≤ (S^n).ncard) ∧
      (∀ T : Set G, T.Finite → Subgroup.closure T = ⊤ →
        ∀ C d : ℕ, ∃ n : ℕ, C * (n+1)^d < ((insert 1 (T ∪ T⁻¹))^n).ncard) ∧
      (let E := lp (fun _ : G => ℂ) 2
       let B := E →L[ℂ] E
       ∃ (L : G →* B) (R : StarSubalgebra ℂ B) (_ : IsClosed (R : Set B)),
        (∀ g ξ x, L g ξ x = ξ (g⁻¹*x)) ∧ (∀ g, L g ∈ unitary B) ∧
        (R : Set B) = closure (Submodule.span ℂ (Set.range L) : Set B) ∧
        (∃ U : G →* R, (∀ g, R.subtype (U g) = L g) ∧ (∀ g, U g ∈ unitary R) ∧
          Dense (Submodule.span ℂ (Set.range U) : Set R) ∧
          ∀ (D : Type v) [CStarAlgebra D] (V : G →* D), (∀ g, V g ∈ unitary D) →
            ∃! π : R →⋆ₐ[ℂ] D, ∀ g, π (U g) = V g) ∧
        (let := CStarAlgebra.spectralOrder R
         let := CStarAlgebra.spectralOrderedRing R
         ∀ (F : Set R), F.Finite → ∀ ε : ℝ, 0 < ε →
           ∃ (D : Type) (_ : CStarAlgebra D) (_ : PartialOrder D) (_ : StarOrderedRing D)
             (_ : FiniteDimensional ℂ D)
             (ψ : R →CP (Fin 2 → D)) (φ : (Fin 2 → D) →CP R),
               (∀ x, ‖ψ x‖ ≤ ‖x‖) ∧ (∀ y, ‖φ y‖ ≤ ‖y‖) ∧
               (∀ (i : Fin 2) (x y : D), x*y = 0 →
                 φ (Pi.single i x) * φ (Pi.single i y) = 0) ∧
               ∀ x ∈ F, ‖φ (ψ x) - x‖ < ε)) ∧
      (∀ (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (U : G →* A),
        (∀ g, U g ∈ unitary A) → Dense (Submodule.span ℂ (Set.range U) : Set A) →
        (∀ (B : Type) [CStarAlgebra B] (V : G →* B), (∀ g, V g ∈ unitary B) →
          ∃! π : A →⋆ₐ[ℂ] B, ∀ g, π (U g) = V g) →
        ∀ (F : Set A), F.Finite → ∀ ε : ℝ, 0 < ε →
          ∃ (D : Type u) (_ : CStarAlgebra D) (_ : PartialOrder D) (_ : StarOrderedRing D)
            (_ : FiniteDimensional ℂ D)
            (ψ : A →CP (Fin 2 → D)) (φ : (Fin 2 → D) →CP A),
              (∀ x, ‖ψ x‖ ≤ ‖x‖) ∧ (∀ y, ‖φ y‖ ≤ ‖y‖) ∧
              (∀ (i : Fin 2) (x y : D), x*y = 0 →
                φ (Pi.single i x) * φ (Pi.single i y) = 0) ∧
              ∀ x ∈ F, ‖φ (ψ x) - x‖ < ε) := by
  refine ⟨EW.Stage.H, inferInstance, EW.Stage.α, EW.Stage.locallyFinite, ?_,
    EW.Stage.fg, EW.Stage.elementary, ⟨EW.Stage.S, EW.Stage.S_fin, EW.Stage.S_gen,
    EW.Stage.growth⟩, EW.Stage.all_balls, ?_, ?_⟩
  · intro s hs
    have : Finite s := Set.finite_coe_iff.mpr hs
    obtain ⟨z,hz⟩ := EW.Stage.local_conj (Subtype.val : s → EW.Stage.H)
    exact ⟨z,fun x hx => hz ⟨x,hx⟩⟩
  · exact ⟨EW.regular EW.Stage.G, EW.reduced EW.Stage.G, EW.reduced_closed _,
      EW.regular_apply, EW.regular_unit, EW.reduced_eq _,
      ⟨EW.left _, EW.left_coe, EW.left_unit, EW.left_dense _, EW.Stage.universal⟩,
      EW.Stage.rank_reduced⟩
  · intro A _ _ _ U hU hd hu
    exact EW.Stage.rank_full hU hd hu

#print axioms eckhardt_wu_counterexample
