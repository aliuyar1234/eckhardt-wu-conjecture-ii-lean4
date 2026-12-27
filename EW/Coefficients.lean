module

public import EW.LocalCircle
public import EW.Strings

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section

variable {N : Type} [Group N] {A : Type*} [CStarAlgebra A]

variable (U : N →* A) (hU : ∀ g, U g ∈ unitary A)

lemma span_mul {x y : A} (hx : x ∈ Submodule.span ℂ (Set.range U))
    (hy : y ∈ Submodule.span ℂ (Set.range U)) : x*y ∈ Submodule.span ℂ (Set.range U) := by
  have hh := Submodule.mul_mem_mul hx hy
  rw [Submodule.span_mul_span] at hh
  refine Submodule.span_mono ?_ hh
  rintro _ ⟨_,⟨g,rfl⟩,_,⟨h,rfl⟩,rfl⟩
  exact ⟨g*h,map_mul U g h⟩

lemma span_U (g : N) : U g ∈ Submodule.span ℂ (Set.range U) :=
  Submodule.subset_span (Set.mem_range_self g)

lemma span_one : (1:A) ∈ Submodule.span ℂ (Set.range U) :=
  Submodule.subset_span ⟨1,map_one U⟩

include hU in
lemma span_star {x : A} (hx : x ∈ Submodule.span ℂ (Set.range U)) :
    star x ∈ Submodule.span ℂ (Set.range U) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g,rfl⟩ := hx
    rw [← unit_inv hU]
    exact span_U _ _
  | zero => rw [star_zero]; exact Submodule.zero_mem _
  | add x y _ _ ih ih' => rw [star_add]; exact Submodule.add_mem _ ih ih'
  | smul a x _ ih => rw [star_smul]; exact Submodule.smul_mem _ _ ih

def lin (U : N →* A) (hU : ∀ g, U g ∈ unitary A) : StarSubalgebra ℂ A where
  carrier := Submodule.span ℂ (Set.range U)
  mul_mem' := span_mul U
  one_mem' := span_one U
  add_mem' := Submodule.add_mem _
  zero_mem' := Submodule.zero_mem _
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r (span_one U)
  star_mem' := span_star U hU

lemma mem_lin {x : A} : x ∈ lin U hU ↔ x ∈ Submodule.span ℂ (Set.range U) := Iff.rfl

lemma lin_mem (g : N) : U g ∈ lin U hU := span_U U g

instance lin_finite [Finite N] : FiniteDimensional ℂ (lin U hU) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range U)

instance lin_closed [Finite N] : IsClosed (lin U hU : Set A) := by
  let := FiniteDimensional.span_of_finite ℂ (Set.finite_range U)
  exact (Submodule.span ℂ (Set.range U)).isClosed_of_finiteDimensional

lemma lin_le {D : StarSubalgebra ℂ A} (h : ∀ g, U g ∈ D) : lin U hU ≤ D := by
  change Submodule.span ℂ (Set.range U) ≤ D.toSubalgebra.toSubmodule
  exact Submodule.span_le.mpr (by rintro _ ⟨g,rfl⟩; exact h g)

lemma commute_lin {x : A} (h : ∀ g, Commute x (U g)) {y : A} (hy : y ∈ lin U hU) :
    Commute x y := by
  rw [mem_lin] at hy
  induction hy using Submodule.span_induction with
  | mem y hy => obtain ⟨g,rfl⟩ := hy; exact h g
  | zero => exact Commute.zero_right _
  | add a b _ _ ih ih' => exact ih.add_right ih'
  | smul c y _ ih => exact ih.smul_right c

def coeff (K : Subgroup N) : StarSubalgebra ℂ A :=
  lin (U.comp K.subtype) (fun k => hU k.val)

lemma in_coeff {K : Subgroup N} {g : N} (hg : g ∈ K) : U g ∈ coeff U hU K :=
  lin_mem _ _ (⟨g,hg⟩ : K)

lemma coeff_le {K : Subgroup N} {D : StarSubalgebra ℂ A} (h : ∀ g ∈ K, U g ∈ D) :
    coeff U hU K ≤ D := lin_le _ _ (fun g => h _ g.property)

lemma coeff_mono {K L : Subgroup N} (h : K ≤ L) : coeff U hU K ≤ coeff U hU L :=
  coeff_le _ _ (fun _ hg => in_coeff _ _ (h hg))

lemma coeff_all (K : Subgroup N) : coeff U hU K ≤ lin U hU := coeff_le _ _ (fun _ _ => lin_mem _ _ _)

instance coeff_finite (K : Subgroup N) [Finite K] : FiniteDimensional ℂ (coeff U hU K) :=
  lin_finite _ _

instance coeff_closed (K : Subgroup N) [Finite K] : IsClosed (coeff U hU K : Set A) := lin_closed _ _

lemma coeff_capture {x : A} (hx : x ∈ lin U hU) :
    ∃ s : Set N, s.Finite ∧ ∀ K : Subgroup N, s ⊆ K → x ∈ coeff U hU K := by
  rw [mem_lin] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g,rfl⟩ := hx
    exact ⟨{g},Set.finite_singleton _,fun K h => in_coeff _ _ (h rfl)⟩
  | zero => exact ⟨∅,Set.finite_empty,fun _ _ => zero_mem _⟩
  | add x y _ _ ih ih' =>
    obtain ⟨s,hs,h⟩ := ih
    obtain ⟨t,ht,h'⟩ := ih'
    exact ⟨s ∪ t,hs.union ht,fun K e =>
      add_mem (h K (Set.subset_union_left.trans e)) (h' K (Set.subset_union_right.trans e))⟩
  | smul c x _ ih =>
    obtain ⟨s,hs,h⟩ := ih
    exact ⟨s,hs,fun K e => Submodule.smul_mem (coeff U hU K).toSubalgebra.toSubmodule c (h K e)⟩

lemma coeff_capture_all {I : Type*} [Finite I] (x : I → A) (hx : ∀ i, x i ∈ lin U hU) :
    ∃ s : Set N, s.Finite ∧ ∀ K : Subgroup N, s ⊆ K → ∀ i, x i ∈ coeff U hU K := by
  choose s hs h using fun i => coeff_capture U hU (hx i)
  exact ⟨⋃ i,s i,Set.finite_iUnion hs,fun K e i => h i K ((Set.subset_iUnion _ i).trans e)⟩

end
end EW
