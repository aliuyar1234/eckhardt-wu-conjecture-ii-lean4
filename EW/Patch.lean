module

public import EW.Projections

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section

variable {I P : Type*} [Fintype I] [Group P] {A : Type*} [CStarAlgebra A]
    {p : I → A} (h : Orth p) {f : I → P →* A} (hc : ∀ i g, Commute (p i) (f i g))

def mix (p v : I → A) := (1 - ∑ i, p i) + ∑ i, p i*v i

lemma mix_eq (p v : I → A) : mix p v = 1 + ∑ i, p i * (v i-1) := by
  simp only [mix,mul_sub,mul_one,Finset.sum_sub_distrib]
  abel

lemma mix_one (p : I → A) : mix p (fun _ => 1) = 1 := by simp [mix_eq]

include h in
lemma mix_mul {x y : I → A} (hx : ∀ i, Commute (p i) (x i)) :
    mix p x * mix p y = mix p (fun i => x i*y i) := by
  let q := 1 - ∑ i, p i
  have hq : IsStarProjection q := (h.sum_proj _).one_sub
  have ho (i : I) : q*p i = 0 := by
    rw [show q = _ from rfl,sub_mul,one_mul,h.sum_mul (Finset.mem_univ _),sub_self]
  have ho' : q * (∑ i, p i*y i) = 0 := by simp only [Finset.mul_sum,← mul_assoc,ho,
    zero_mul,Finset.sum_const_zero]
  have hm (i : I) (b : A) : p i*x i * b = x i*(p i*b) := by rw [(hx i).eq,mul_assoc]
  have ho'' : (∑ i, p i*x i) * q = 0 := by
    rw [Finset.sum_mul]
    exact Finset.sum_eq_zero fun i _ => by rw [hm,hq.orth_rev (h.proj i) (ho i),mul_zero]
  have he (i : I) : p i*x i * (∑ j, p j*y j) = p i * (x i*y i) := by
    rw [Finset.mul_sum,Fintype.sum_eq_single i]
    · rw [hm,← mul_assoc (p i),(h.proj i).idem,← mul_assoc,← (hx i).eq,mul_assoc]
    · intro j hj
      rw [hm,← mul_assoc (p i),h.zero i j (Ne.symm hj),zero_mul,mul_zero]
  unfold mix
  change (q + _) * (q + _) = q + _
  rw [add_mul,mul_add,mul_add,hq.idem,ho',ho'',zero_add,add_zero,Finset.sum_mul]
  simp only [he]

include h in
lemma mix_star {x : I → A} (hx : ∀ i, Commute (p i) (x i)) :
    star (mix p x) = mix p (fun i => star (x i)) := by
  have he (i : I) : star (p i*x i) = p i * star (x i) := by
    rw [(hx i).eq,star_mul,(h.proj i).star_eq]
  rw [mix,star_add,star_sum,(h.sum_proj _).one_sub.star_eq]
  simp only [he,mix]

include h hc in
def patch (h : Orth p) (hc : ∀ i g, Commute (p i) (f i g)) : P →* A where
  toFun g := mix p (fun i => f i g)
  map_one' := by simp only [map_one,mix_one]
  map_mul' x y := by simp only [map_mul,mix_mul h (fun i => hc i x)]

lemma patch_apply (h : Orth p) (hc : ∀ i g, Commute (p i) (f i g)) (g : P) :
    patch h hc g = mix p (fun i => f i g) := rfl

lemma patch_diff (h : Orth p) (hc : ∀ i g, Commute (p i) (f i g)) (g : P) :
    patch h hc g = 1 + ∑ i, p i*(f i g-1) := mix_eq _ _

include h hc in
lemma patch_unit (hu : ∀ i g, f i g ∈ unitary A) (g : P) : patch h hc g ∈ unitary A := by
  have he : star (patch h hc g) = patch h hc g⁻¹ := by
    rw [patch_apply,patch_apply,mix_star h (fun i => hc i g)]
    simp only [fun i => unit_inv (hu i) g]
  constructor
  · rw [he,← map_mul,inv_mul_cancel,map_one]
  · rw [he,← map_mul,mul_inv_cancel,map_one]

include h hc in
lemma patch_in {D : StarSubalgebra ℂ A} (hp : ∀ i, p i ∈ D) (hf : ∀ i g, f i g ∈ D)
    (g : P) : patch h hc g ∈ D := by
  rw [patch_diff]
  exact D.add_mem D.one_mem (sum_mem fun i _ => D.mul_mem (hp i) (D.sub_mem (hf i g) D.one_mem))

include h hc in
lemma patch_fix (g : P) {x : A} (hf : ∀ i, f i g = x)
    (hp : (∑ i, p i)*(x - 1) = x-1) : patch h hc g = x := by
  rw [patch_diff]
  simp only [hf,← Finset.sum_mul,hp,add_sub_cancel]

end
end EW
