module

public import EW.Lamps

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section

variable {N : Type} [Group N] {A : Type*} [CStarAlgebra A]

namespace Lamps
open scoped Classical
variable {F K : Subgroup N} [Fintype F] (l : Lamps F) (s : System N A)

lemma b_expr : 1 - s.u l.a = l.b s + l.b s := by
  let d := Signs.bit.pi F
  let f := s.u.comp l.u
  let S := neg F
  have he (x : Bits F) :
      (1-s.u l.a) * d.atom f x = if x 1 = -1 then d.atom f x + d.atom f x else 0 := by
    have hh := d.eigen f x (flip F)
    rw [show d.χ x (flip F) = x 1 from Signs.bit_single x 1] at hh
    change (1-f (flip F))*_ = _
    rw [sub_mul,one_mul,hh]
    rcases Int.units_eq_one_or (x 1) with h|h
    · rw [h,map_one,one_smul,sub_self,ite_eq_right (by decide : (1:ℤˣ) ≠ -1)]
    · rw [h,signC_neg,neg_smul,one_smul,sub_neg_eq_add,ite_eq_left rfl]
  calc
    _ = (1-s.u l.a) * ∑ x, d.atom f x := by rw [d.atom_sum,mul_one]
    _ = ∑ x ∈ S, (d.atom f x + d.atom f x) := by
      unfold S neg
      rw [Finset.mul_sum,Finset.sum_filter]
      exact Finset.sum_congr rfl fun x _ => he x
    _ = _ := Finset.sum_add_distrib

lemma b_neg : s.u l.a * l.b s = -l.b s := by
  have hh := congrArg (· * l.b s) (l.b_expr s)
  rw [sub_mul,one_mul,add_mul,(l.b_proj s).idem] at hh
  exact eq_neg_of_add_eq_zero_left (by
    calc
      _ = (l.b s + l.b s) - (l.b s - s.u l.a * l.b s) := by abel
      _ = _ := by rw [hh,sub_self])

lemma a_fixed {x : A} (h : l.b s * x = 0) : s.u l.a * x = x := by
  have he := congrArg (· * x) (l.b_expr s)
  rw [sub_mul,one_mul,add_mul,h,add_zero] at he
  exact (sub_eq_zero.mp he).symm

lemma b_mem (h : ∀ g, l.u g ∈ K) : l.b s ∈ s.D K :=
  (Signs.bit.pi F).region_mem _ (fun g => s.memD (h g)) _

lemma d_mem (h : ∀ g, l.u g ∈ K) : l.d s ∈ s.D K :=
  (Signs.bit.pi F).atom_mem _ (fun g => s.memD (h g)) _

variable [Finite K]
lemma pb (h : ∀ g, l.u g ∈ K) : s.p K * l.b s = l.b s := by
  have he : s.e K * l.b s = 0 := by
    have he := congrArg (· * l.b s) (s.e_right K (h (flip F)))
    change s.e K * s.u l.a * l.b s = _ at he
    rw [mul_assoc,l.b_neg,mul_neg] at he
    have h2 : (2:ℂ) • (s.e K * l.b s) = 0 := by
      rw [two_smul,← neg_eq_iff_add_eq_zero,he]
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  rw [System.p,sub_mul,one_mul,he,sub_zero]

lemma pd (h : ∀ g, l.u g ∈ K) : s.p K * l.d s = l.d s :=
  (congrArg (s.p K * ·) (l.bd s).symm).trans (by rw [← mul_assoc,l.pb s h,l.bd])

end Lamps
end
end EW
