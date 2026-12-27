module

public import EW.Corner

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section

variable {N : Type} [Group N] {A : Type*} [CStarAlgebra A]

namespace System
variable (s : System N A)

def Conjugate (x : A) : Prop :=
  ∃ (g : N) (v : A) (hv : v ∈ unitary A), v ∈ s.C ∧ x = Ad hv (s.u g)

def Based (K : Subgroup N) [Finite K] (x : A) : Prop :=
  x ∈ s.D K ∧ s.p K * (x-1) = x-1

lemma forward_pow {x : A} (hx : x ∈ s.C) (n : ℕ) : (s.θ^n) x ∈ s.C := by
  induction n with
  | zero => rw [pow_zero]; exact hx
  | succ n ih => rw [pow_succ',StarAlgEquiv.mul_apply]; exact s.forward ih

variable {s} {x : A}

lemma Conjugate.unit (h : s.Conjugate x) : x ∈ unitary A := by
  obtain ⟨g,v,hv,_,rfl⟩ := h
  exact Unitary.map_mem (Ad hv) (s.unit g)

lemma Conjugate.mem (h : s.Conjugate x) : x ∈ s.C := by
  obtain ⟨g,v,hv,he,rfl⟩ := h
  exact ad_mem hv he (s.mem _)

lemma Conjugate.next (h : s.Conjugate x) : s.Conjugate (s.θ x) := by
  obtain ⟨g,v,hv,he,rfl⟩ := h
  exact ⟨s.α g,s.θ v,Unitary.map_mem _ hv,s.forward he,by rw [ad_auto,s.act]⟩

lemma Conjugate.has_support (h : s.Conjugate x) :
    ∃ t : Set N, t.Finite ∧ ∀ (K : Subgroup N) [Finite K], t ⊆ K → s.Based K x := by
  obtain ⟨g,v,hv,he,rfl⟩ := h
  obtain ⟨t,ht,ht'⟩ := coeff_capture s.u s.unit he
  refine ⟨insert g t,ht.insert _,fun K _ hK => ?_⟩
  have hg := hK (Set.mem_insert _ _)
  have hy := ht' K ((Set.subset_insert _ _).trans hK)
  refine ⟨ad_mem hv hy (s.memD hg),?_⟩
  have hp := ad_fix hv (s.p_comm K hy).symm
  have hh := congrArg (Ad hv) (s.p_left K hg)
  rwa [map_mul,map_sub,map_one,hp] at hh

lemma support_all {I : Type*} [Finite I] (hr : Rich N) (x : I → A)
    (hx : ∀ i, s.Conjugate (x i)) :
    ∃ (L : Subgroup N) (_ : Finite L), ∀ i, s.Based L (x i) ∧ s.Based L (s.θ (x i)) := by
  choose t ht h using fun i => (hx i).has_support
  choose v hv h' using fun i => (hx i).next.has_support
  let T := (⋃ i,t i) ∪ (⋃ i,v i)
  have hT : T.Finite := (Set.finite_iUnion ht).union (Set.finite_iUnion hv)
  let L := Subgroup.closure T
  have hl : Finite L := hr.localFinite _ hT
  exact ⟨L,hl,fun i => ⟨h i L (fun _ hw => Subgroup.subset_closure (.inl
    (Set.mem_iUnion.mpr ⟨i,hw⟩))),h' i L (fun _ hw => Subgroup.subset_closure
      (.inr (Set.mem_iUnion.mpr ⟨i,hw⟩)))⟩⟩

variable {K : Subgroup N} [Finite K]

lemma Based.right (h : s.Based K x) : (x-1)*s.p K = x-1 := by
  rw [← ((s.p_comm K h.1).sub_right (Commute.one_right _)).eq,h.2]

lemma Based.cut_fix (h : s.Based K x) {z : A} (hu : z ∈ unitary A)
    (ha : z * s.p K = s.p K) (hb : s.p K * z = s.p K) :
    Ad hu x = x := by
  have hh : Commute z (x-1) := by
    calc
      z*(x-1) = z*(s.p K * (x-1)) := by rw [h.2]
      _ = x-1 := by rw [← mul_assoc,ha,h.2]
      _ = (x-1)*s.p K := h.right.symm
      _ = (x-1)*z := by rw [← hb,← mul_assoc,h.right]
  apply ad_fix hu
  simpa only [sub_add_cancel] using hh.add_right (Commute.one_right z)

end System
end
end EW
