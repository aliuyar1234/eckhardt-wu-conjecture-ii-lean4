module

public import EW.VectorTrace
public import EW.Rohlin

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section

open scoped ComplexOrder CStarAlgebra InnerProductSpace Classical

variable {G : Type} [Group G]

universe v

def Universal {A : Type*} [CStarAlgebra A] (U : G →* A) : Prop :=
  ∀ (B : Type v) [CStarAlgebra B] (V : G →* B), (∀ g, V g ∈ unitary B) →
    ∃! π : A →⋆ₐ[ℂ] B, ∀ g, π (U g) = V g

namespace Stage
open scoped CStarAlgebra
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {U : Stage.G →* A}

theorem rank_of_regular (hU : ∀ g, U g ∈ unitary A)
    (hd : Dense (Submodule.span ℂ (Set.range U) : Set A))
    (π : A →⋆ₐ[ℂ] Operators Stage.G) (hπ : ∀ g, π (U g) = regular Stage.G g) : RankLE A 1 :=
  rank (vecTrace_tracial π hπ hd) (vecTrace_delta π hπ) hU hd

theorem rank_full (hU : ∀ g, U g ∈ unitary A)
    (hd : Dense (Submodule.span ℂ (Set.range U) : Set A))
    (hu : Universal.{0,_} U) : RankLE A 1 := by
  obtain ⟨π,hπ,_⟩ := hu _ (regular Stage.G) regular_unit
  exact rank_of_regular hU hd π hπ

theorem rank_reduced :
    let := CStarAlgebra.spectralOrder (reduced Stage.G)
    let := CStarAlgebra.spectralOrderedRing (reduced Stage.G)
    RankLE (reduced Stage.G) 1 := by
  let := CStarAlgebra.spectralOrder (reduced Stage.G)
  let := CStarAlgebra.spectralOrderedRing (reduced Stage.G)
  exact rank_of_regular left_unit (left_dense _) (reduced Stage.G).subtype left_coe

end Stage
end
end EW
