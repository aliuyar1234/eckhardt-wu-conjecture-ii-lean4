module

public import EW.Stack

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section

variable {A : Type*} [CStarAlgebra A] {x y p q : A}

def align (x y : A) := x*star y + (1-x*star x)*(1-y*star y)

lemma align_star (x y : A) : star (align x y) = align y x := by
  simp only [align,star_add,star_sub,star_mul,star_one,star_star]

lemma align_map (hx : Initial q x) (hy : Initial q y) : align x y * y = x := by
  rw [align,add_mul,mul_assoc,hy.init,hx.right,mul_assoc,sub_mul 1 (y*star y),one_mul,hy.range_eq,sub_self,
    mul_zero,add_zero]

lemma align_delta (hx : Initial q x) (hy : Initial q y) :
    ‖align x y - 1‖ ≤ 2*‖x-y‖ := by
  have he : x*star y*(1-y*star y) = 0 := by
    rw [mul_sub,mul_one,← mul_assoc,mul_assoc x (star y) y,hy.init,hx.right,sub_self]
  have h : align x y - 1 = (x-y)*star y - (x*star (x-y))*(1-y*star y) := by
    rw [align,star_sub,mul_sub x,sub_mul (x*star x),he]
    noncomm_ring
  rw [h,two_mul]
  apply (norm_sub_le _ _).trans
  exact add_le_add (norm_right_le _ (by rw [norm_star]; exact hy.norm_le))
    ((norm_right_le _ hy.fin.one_sub.norm_le).trans
      ((norm_left_le hx.norm_le _).trans_eq (norm_star _)))

lemma align_disjoint {z : A} (hz : star x*z=0) (hz' : star y*z=0) : align x y * z = z := by
  rw [align,add_mul,mul_assoc,hz',mul_zero,zero_add,mul_assoc,sub_mul 1 (y*star y),one_mul,mul_assoc y,hz',
    mul_zero,sub_zero,sub_mul,one_mul,mul_assoc,hz,mul_zero,sub_zero]

lemma align_right {z : A} (hz : z*x=0) (hz' : z*y=0) : z * align x y = z := by
  rw [align,mul_add,← mul_assoc,hz,zero_mul,zero_add,← mul_assoc,mul_sub z 1 (x*star x),mul_one,
    ← mul_assoc,hz,zero_mul,sub_zero,mul_sub,mul_one,← mul_assoc,hz',zero_mul,sub_zero]

lemma align_outside {z : A} (hp : IsStarProjection p) (hx : p*x=x) (hy : p*y=y)
    (hz : z*p=0) (hz' : p*z=0) : Commute (align x y) z := by
  have ha (a : A) (he : p*a=a) : z*a = 0 := by
    calc
      _ = z*(p*a) := by rw [he]
      _ = _ := by rw [← mul_assoc,hz,zero_mul]
  have hb (a : A) (he : p*a=a) : star a*z = 0 := by
    have hh := congrArg star he
    rw [star_mul,hp.star_eq] at hh
    calc
      _ = star a*p*z := by rw [hh]
      _ = _ := by rw [mul_assoc,hz',mul_zero]
  rw [commute_iff_eq,align_disjoint (hb x hx) (hb y hy),align_right (ha x hx) (ha y hy)]

lemma align_commute (hp : IsStarProjection p) (hx : p*x=x) (hy : p*y=y) :
    Commute (align x y) p := by
  have hh := align_outside hp hx hy hp.cancel_left hp.cancel_right
  simpa only [sub_sub_cancel] using (Commute.one_right (align x y)).sub_right hh

lemma align_intertwine (ho : q*p=0)
    (hx : Initial q x) (hy : Initial q y) (hx' : p*x=x) (hy' : p*y=y) :
    align x y * y = x * align x y := by
  have he : x*p = 0 := by
    calc
      _ = x*q*p := by rw [hx.right]
      _ = _ := by rw [mul_assoc,ho,mul_zero]
  have hz (v : A) (hv : p*v=v) : x*v=0 := by
    calc
      _ = x*(p*v) := by rw [hv]
      _ = _ := by rw [← mul_assoc,he,zero_mul]
  rw [align_map hx hy,align_right (hz x hx') (hz y hy')]

lemma polar_commute [PartialOrder A] [StarOrderedRing A] {d x : A} (hd : IsUnit d)
    (h : Commute d x) (h' : Commute (star d) x) : Commute (polar d) x :=
  polar_move hd h.eq h'.eq

variable {N : Type} [Group N] {s : System N A} {E : Subgroup N}

lemma Central.aligned (hx : Central s E x) (hy : Central s E y) : Central s E (align x y) :=
  (hx.mul hy.adj).add ((Central.one.sub (hx.mul hx.adj)).mul (Central.one.sub (hy.mul hy.adj)))

lemma Central.polarized [PartialOrder A] [StarOrderedRing A] (hx : Central s E x) (hu : IsUnit x) :
    Central s E (polar x) := fun _ hz => polar_commute hu (hx _ hz) (hx.adj _ hz)

end
end EW
