module

public import EW.Correction
public import Mathlib.Algebra.Star.Orthogonal
public import Mathlib.Analysis.CStarAlgebra.GelfandDuality

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace IsStarProjection
variable {A : Type*} [CStarAlgebra A] {p q : A} (hp : IsStarProjection p) (hq : IsStarProjection q)
include hp
lemma star_eq : star p = p := hp.isSelfAdjoint.star_eq
lemma idem : p*p = p := hp.isIdempotentElem.eq
lemma cancel_left : (1-p)*p = 0 := by rw [sub_mul,one_mul,hp.idem,sub_self]
lemma cancel_right : p*(1-p) = 0 := by rw [mul_sub,mul_one,hp.idem,sub_self]
include hq
lemma orth_rev (h : p*q = 0) : q*p = 0 := by
  simpa only [star_mul,hp.star_eq,hq.star_eq,star_zero] using congrArg star h
lemma sub_rev (h : p*q = q) : q*p = q := by
  simpa only [star_mul,hp.star_eq,hq.star_eq] using congrArg star h
lemma diff (h : p*q = q) : IsStarProjection (p-q) := by
  have hh := hp.sub_rev hq h
  constructor
  · rw [IsIdempotentElem,sub_mul,mul_sub,mul_sub,hp.idem,hq.idem,h,hh,sub_self,sub_zero]
  · rw [IsSelfAdjoint,star_sub,hp.star_eq,hq.star_eq]
lemma ortho (h : p*q = 0) : IsStarOrtho p q :=
  ⟨by rw [hq.star_eq,h],by rw [hq.star_eq,hp.orth_rev hq h]⟩
end IsStarProjection

namespace EW
noncomputable section
variable {I : Type*} {A : Type*} [CStarAlgebra A]

lemma norm_ortho_sum {x : I → A} {ε : ℝ} (he : 0 ≤ ε)
    (ho : ∀ i j, i ≠ j → IsStarOrtho (x i) (x j)) (hx : ∀ i, ‖x i‖ ≤ ε) (t : Finset I) :
    ‖∑ i ∈ t, x i‖ ≤ ε := by
  classical
  induction t using Finset.induction with
  | empty => rwa [Finset.sum_empty,norm_zero]
  | insert j t hj ih =>
    have h : IsStarOrtho (x j) (∑ i ∈ t, x i) :=
      IsStarOrtho.sum_right fun i hi => ho _ _ (by rintro rfl; exact hj hi)
    rw [Finset.sum_insert hj,h.norm_add]
    exact max_le (hx j) ih

lemma zero_mul_meet {p q x y : A} (ho : p*q = 0) (hx : x*p = x) (hy : q*y = y) :
    x*y = 0 := by
  calc
    _ = x*p * (q*y) := by rw [hx,hy]
    _ = _ := by rw [mul_assoc,← mul_assoc p,ho,zero_mul,mul_zero]

lemma ortho_meet {p q x y : A} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (ho : p*q = 0) (hx : x*p = x) (hx' : p*x = x) (hy : y*q = y) (hy' : q*y = y) :
    IsStarOrtho x y := by
  constructor
  · exact zero_mul_meet ho hx (by simpa only [star_mul,hq.star_eq] using congrArg star hy)
  · exact zero_mul_meet (hp.orth_rev hq ho)
      (by simpa only [star_mul,hq.star_eq] using congrArg star hy') hx'

structure Orth (p : I → A) : Prop where
  proj : ∀ i, IsStarProjection (p i)
  zero : ∀ i j, i ≠ j → p i * p j = 0

namespace Orth
variable {p : I → A} (h : Orth p)
include h

lemma sum_proj (s : Finset I) : IsStarProjection (∑ i ∈ s, p i) :=
  IsStarProjection.sum (fun i _ => h.proj i)
    (fun i _ j _ hij => (h.proj i).ortho (h.proj j) (h.zero i j hij))

lemma map (β : Aut A) : Orth (fun i => β (p i)) :=
  ⟨fun i => (h.proj i).map β,fun i j he => by rw [← map_mul,h.zero i j he,map_zero]⟩

lemma reindex {J : Type*} {f : J → I} (hf : Function.Injective f) : Orth (fun j => p (f j)) :=
  ⟨fun j => h.proj (f j),fun _ _ he => h.zero _ _ (hf.ne he)⟩

lemma mul_sum {s : Finset I} {i : I} (hi : i ∈ s) : p i * ∑ j ∈ s, p j = p i := by
  rw [Finset.mul_sum,Finset.sum_eq_single_of_mem i hi,(h.proj i).idem]
  exact fun j _ hj => h.zero _ _ (Ne.symm hj)

lemma sum_mul {s : Finset I} {i : I} (hi : i ∈ s) : (∑ j ∈ s, p j) * p i = p i := by
  rw [Finset.sum_mul,Finset.sum_eq_single_of_mem i hi,(h.proj i).idem]
  exact fun j _ hj => h.zero _ _ hj

lemma sum_disjoint {s t : Finset I} (hst : ∀ i ∈ s, ∀ j ∈ t, i ≠ j) :
    (∑ i ∈ s, p i) * (∑ j ∈ t, p j) = 0 := by
  rw [Finset.sum_mul]
  exact Finset.sum_eq_zero fun i hi => by
    rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun j hj => h.zero i j (hst i hi j hj)

lemma compress {q : A} (hq : IsStarProjection q) (hc : ∀ i, Commute (p i) q) :
    Orth (fun i => q * p i) := by
  refine ⟨fun i => hq.mul (h.proj _) (hc i).symm,fun i j he => ?_⟩
  rw [(hc i).mul_mul_mul_comm,h.zero _ _ he,mul_zero]

lemma bound [Fintype I] {x : I → A} {ε : ℝ} (he : 0 ≤ ε) (hx : ∀ i, ‖x i‖ ≤ ε)
    (hc : ∀ i, Commute (p i) (x i)) :
    ‖∑ i, p i * x i‖ ≤ ε := by
  have hp (i : I) : p i * (p i*x i) = p i*x i := by rw [← mul_assoc,(h.proj i).idem]
  have hp' (i : I) : p i * x i * p i = p i*x i := by rw [mul_assoc,← (hc i).eq,hp]
  exact norm_ortho_sum he (fun i j hij => ortho_meet (h.proj i) (h.proj j)
    (h.zero i j hij) (hp' i) (hp i) (hp' j) (hp j))
    (fun i => (norm_left_le (h.proj i).norm_le _).trans (hx i)) _

end Orth
end
end EW
