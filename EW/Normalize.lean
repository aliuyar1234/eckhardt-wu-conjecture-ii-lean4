module

public import EW.Kernel

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section

variable {N : Type} [Group N] {A : Type*} [CStarAlgebra A]

lemma isometric_factor {z : A} (hz : IsUnit z) {D : StarSubalgebra ℂ A}
    [IsClosed (D : Set A)] [FiniteDimensional ℂ D] (hd : z ∈ D)
    [PartialOrder A] [StarOrderedRing A] (hp : 0 ≤ z) :
    ∃ b ∈ D, star b * z * b = 1 := by
  let r := CFC.sqrt z
  have hr : IsUnit r := (CFC.isUnit_sqrt_iff z hp).mpr hz
  have he : star r * r = z := by rw [(CFC.sqrt_nonneg z).star_eq,CFC.sqrt_mul_sqrt_self _ hp]
  let b := Ring.inverse r
  have h : r*b = 1 := Ring.mul_inverse_cancel _ hr
  refine ⟨b,inv_in (D := D) (sqrt_in hd) hr,?_⟩
  rw [← he,← mul_assoc,← star_mul,h,star_one,one_mul,h]

lemma Frame.fold {I : Type*} [Fintype I] {p : A} {w : I → A} (h : Frame p w) (a : I → A) :
    star (∑ i, w i*a i) * (∑ i, w i*a i) = ∑ i, star (a i)*p*a i := by
  classical
  rw [star_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum,Fintype.sum_eq_single i]
  · rw [star_mul,mul_assoc,← mul_assoc (star (w i)),h.init,mul_assoc]
  · intro j hji
    rw [star_mul,mul_assoc,← mul_assoc (star (w i)),h.cross i j (Ne.symm hji),zero_mul,mul_zero]

namespace Lamps
variable {F K : Subgroup N} [Fintype F] [Fintype K] [IsSimpleGroup K]
    (l : Lamps F) (s : System N A) (hl : ∀ g, l.u g ∈ K)

include hl in
lemma Y_normal : ∃ c ∈ s.D K, star c * l.Y s K * c = s.p K := by
  let := CStarAlgebra.spectralOrder A
  let := CStarAlgebra.spectralOrderedRing A
  have hpos : 0 ≤ l.Y s K + s.e K := add_nonneg
    (Finset.sum_nonneg fun g _ => star_left_conjugate_nonneg (l.b_proj s).nonneg (s.u g.val))
    (s.e_proj K).nonneg
  obtain ⟨c,hc,he⟩ := isometric_factor (l.Y_invertible s hl)
    (D := s.D K) ((s.D K).add_mem (l.Y_mem s hl) (s.e_mem K)) hpos
  have hp : (l.Y s K + s.e K) * s.p K = l.Y s K := by
    rw [add_mul,l.Y_support s hl,show s.e K * s.p K = 0 from (s.e_proj K).cancel_right,add_zero]
  refine ⟨c,hc,?_⟩
  calc
    _ = star c * ((l.Y s K + s.e K) * s.p K) * c := by rw [hp]
    _ = star c * (l.Y s K + s.e K) * c * s.p K := by
      rw [mul_assoc, mul_assoc (l.Y s K + _), (s.p_comm K hc).eq]
      simp only [mul_assoc]
    _ = _ := by rw [he,one_mul]

include hl in
lemma full_move {p q : A} (hp : IsStarProjection p) (hpc : ∀ x ∈ s.D K, Commute p x)
    {w : K → A} (hw : Frame (l.b s * p) w) (hin : ∀ i, w i ∈ s.C)
    (hq : ∀ i, q*w i = w i) :
    ∃ v ∈ s.C, Initial (s.p K*p) v ∧ q*v = v := by
  obtain ⟨c,hc,he⟩ := l.Y_normal s hl
  let a (g : K) := s.u g.val * c
  have ha (g : K) : a g ∈ s.D K := (s.D K).mul_mem (s.memD g.property) hc
  refine ⟨∑ g, w g*a g,sum_mem (fun g _ => s.C.mul_mem (hin g) (s.DC K (ha g))),
    ⟨(s.p_proj K).mul hp (hpc _ (s.p_mem K)).symm,?_⟩,?_⟩
  · rw [hw.fold]
    calc
      _ = ∑ g : K, star c * (star (s.u g.val) * l.b s * s.u g.val) * c * p := by
        apply Finset.sum_congr rfl
        intro g _
        rw [mul_assoc, mul_assoc (l.b s), (hpc _ (ha g)).eq]
        simp only [a,star_mul,mul_assoc]
      _ = star c * l.Y s K * c * p := by simp only [Y,Finset.mul_sum,Finset.sum_mul]
      _ = _ := by rw [he]
  · simp only [Finset.mul_sum,← mul_assoc,hq]

end Lamps
end
end EW
