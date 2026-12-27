module

public import EW.Shear

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section
variable {A : Type*} [CStarAlgebra A] {I : Type*} {p q v w : A}

structure Initial (p v : A) : Prop where
  proj : IsStarProjection p
  init : star v * v = p

namespace Initial
variable (h : Initial p v)
include h

lemma right : v*p = v := by
  have hh : v*(1-p) = 0 := by
    apply star_mul_self_eq_zero.mp
    rw [star_mul,mul_assoc,← mul_assoc (star v),h.init,h.proj.cancel_right,mul_zero]
  rw [mul_sub,mul_one] at hh
  exact (sub_eq_zero.mp hh).symm

lemma left : p * star v = star v := by
  simpa only [star_mul,h.proj.star_eq] using congrArg star h.right

lemma fin : IsStarProjection (v * star v) := by
  constructor
  · rw [IsIdempotentElem,mul_assoc,← mul_assoc (star v) v,h.init,h.left]
  · rw [IsSelfAdjoint,star_mul,star_star]

lemma range_eq : v * star v * v = v := by rw [mul_assoc,h.init,h.right]

lemma norm_le : ‖v‖ ≤ 1 := by
  have hh : ‖v‖ * ‖v‖ ≤ 1 := by rw [← CStarRing.norm_star_mul_self,h.init]; exact h.proj.norm_le
  nlinarith [norm_nonneg v]

lemma map (β : Aut A) : Initial (β p) (β v) :=
  ⟨h.proj.map _,by rw [← map_star,← map_mul,h.init]⟩

omit h in
lemma range_sub (h' : q*v = v) : q*(v*star v) = v*star v := by rw [← mul_assoc,h']

lemma left_of_range (h' : q*(v*star v) = v*star v) : q*v = v := by
  have he := congrArg (· * v) h'
  rwa [mul_assoc q (v * star v),h.range_eq] at he

end Initial

lemma col_orth {x y : A} (hp : IsStarProjection p) (ho : p*q = 0)
    (hx : p*x = x) (hy : q*y = y) : star x * y = 0 :=
  zero_mul_meet ho (by simpa only [star_mul,hp.star_eq] using congrArg star hx) hy

lemma row_orth {x y : A} (hq : IsStarProjection q) (ho : p*q = 0)
    (hx : x*p = x) (hy : y*q = y) : x * star y = 0 :=
  zero_mul_meet ho hx (by simpa only [star_mul,hq.star_eq] using congrArg star hy)

lemma contract_unit (hv : v ∈ unitary A) (hp : IsStarProjection p) :
    Initial p (v*p) := by
  refine ⟨hp,?_⟩
  rw [star_mul,hp.star_eq,mul_assoc,← mul_assoc (star v),Unitary.star_mul_self_of_mem hv,
    one_mul,hp.idem]

lemma range_unit (hv : v ∈ unitary A) (hp : IsStarProjection p) :
    v*p*star (v*p) = Ad hv p := by
  rw [star_mul,hp.star_eq,← mul_assoc,mul_assoc v,hp.idem,ad_apply]

structure Frame (p : A) (x : I → A) : Prop where
  proj : IsStarProjection p
  init : ∀ i, star (x i)*x i = p
  cross : ∀ i j, i ≠ j → star (x i)*x j = 0

namespace Frame
variable {x : I → A} (h : Frame p x)
include h

lemma col (i : I) : Initial p (x i) := ⟨h.proj,h.init i⟩

lemma ranges : Orth (fun i => x i*star (x i)) := by
  refine ⟨fun i => (h.col i).fin,fun i j he => ?_⟩
  rw [mul_assoc,← mul_assoc (star (x i)),h.cross i j he,zero_mul,mul_zero]

lemma gram [DecidableEq I] (i j : I) : star (x i)*x j = if i = j then p else 0 := by
  split
  · rename_i he; rw [he,h.init]
  · exact h.cross _ _ ‹_›

lemma transform {J : Type*} {f : J → I} (hf : Function.Injective f) : Frame p (fun j => x (f j)) :=
  ⟨h.proj,fun _ => h.init _,fun _ _ h' => h.cross _ _ (hf.ne h')⟩

lemma sum_sq [Fintype I] : star (∑ i, x i) * (∑ i, x i) = (Fintype.card I : ℂ) • p := by
  classical
  rw [star_sum,Finset.sum_mul]
  have he (i : I) : star (x i) * (∑ j, x j) = p := by simp [Finset.mul_sum,h.gram]
  simp only [he,Finset.sum_const,Finset.card_univ,Nat.cast_smul_eq_nsmul]

end Frame
end
end EW
