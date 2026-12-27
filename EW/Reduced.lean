module

public import EW.Regular

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section

open scoped ComplexOrder CStarAlgebra InnerProductSpace Classical

variable {G : Type} [Group G]

def reduced (G : Type) [Group G] : StarSubalgebra ℂ (Operators G) :=
  (lin (regular G) regular_unit).topologicalClosure

lemma reduced_eq (G : Type) [Group G] : (reduced G : Set (Operators G)) =
    closure (Submodule.span ℂ (Set.range (regular G)) : Set (Operators G)) := rfl

instance reduced_closed (G : Type) [Group G] : IsClosed (reduced G : Set (Operators G)) :=
  StarSubalgebra.isClosed_topologicalClosure _

def left (G : Type) [Group G] : G →* reduced G :=
  (regular G).codRestrict (reduced G) (fun g =>
    StarSubalgebra.le_topologicalClosure _ (lin_mem _ _ g))

lemma left_coe (g : G) : (reduced G).subtype (left G g) = regular G g := rfl

lemma left_unit (g : G) : left G g ∈ unitary (reduced G) :=
  ⟨Subtype.ext (regular_unit g).1,Subtype.ext (regular_unit g).2⟩

lemma lift_span {x : Operators G} (hx : x ∈ Submodule.span ℂ (Set.range (regular G))) :
    ∃ y ∈ Submodule.span ℂ (Set.range (left G)), (reduced G).subtype y = x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g,rfl⟩ := hx
    exact ⟨_,span_U (left G) g,rfl⟩
  | zero => exact ⟨0,Submodule.zero_mem _,map_zero _⟩
  | add x y _ _ ih ih' =>
    obtain ⟨v,hv,rfl⟩ := ih
    obtain ⟨w,hw,rfl⟩ := ih'
    exact ⟨v+w,Submodule.add_mem _ hv hw,map_add _ _ _⟩
  | smul a x _ ih =>
    obtain ⟨v,hv,rfl⟩ := ih
    exact ⟨a • v,Submodule.smul_mem _ a hv,map_smul _ _ _⟩

lemma left_dense (G : Type) [Group G] :
    Dense (Submodule.span ℂ (Set.range (left G)) : Set (reduced G)) := by
  intro x
  apply Metric.mem_closure_iff.mpr
  intro ε he
  have hh : x.val ∈ closure (Submodule.span ℂ (Set.range (regular G)) : Set (Operators G)) :=
    x.property
  obtain ⟨y,hy,hy'⟩ := Metric.mem_closure_iff.mp hh ε he
  obtain ⟨z,hz,rfl⟩ := lift_span hy
  exact ⟨z,hz,hy'⟩

variable {A : Type*} [CStarAlgebra A] {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]

lemma dense_linear {U : G →* A} (hd : Dense (Submodule.span ℂ (Set.range U) : Set A))
    {f g : A →ₗ[ℂ] B} (hf : Continuous f) (hg : Continuous g) (he : ∀ a, f (U a) = g (U a))
    (x : A) : f x = g x := by
  refine hd.induction (P := fun y => f y = g y) ?_ (isClosed_eq hf hg) x
  intro y hy
  change y ∈ Submodule.span ℂ (Set.range U) at hy
  induction hy using Submodule.span_induction with
  | mem y hy => obtain ⟨a,rfl⟩ := hy; exact he a
  | zero => rw [map_zero,map_zero]
  | add _ _ _ _ ih ih' => rw [map_add,map_add,ih,ih']
  | smul _ _ _ ih => rw [map_smul,map_smul,ih]

end
end EW
