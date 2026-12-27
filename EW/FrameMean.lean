module

public import EW.Normalize

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section

variable {N : Type} [Group N] {A : Type*} [CStarAlgebra A]

def amp (n : ℕ) : ℂ := ((Real.sqrt (n:ℝ))⁻¹ : ℝ)
lemma amp_star (n : ℕ) : star (amp n) = amp n := by rw [amp,Complex.star_def,Complex.conj_ofReal]

lemma amp_scale {n : ℕ} (hn : 0 < n) : amp n * amp n * n = 1 := by
  have he : (Real.sqrt (n:ℝ))⁻¹ * (Real.sqrt (n:ℝ))⁻¹ * n = 1 := by
    rw [← mul_inv,← sq,Real.sq_sqrt (by positivity),inv_mul_cancel₀ (by positivity)]
  simpa only [amp,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_one] using
    congrArg Complex.ofReal he

lemma amp_norm (n : ℕ) : ‖amp n‖ = (Real.sqrt n)⁻¹ :=
  Complex.norm_of_nonneg (by positivity)

def mean {I : Type*} [Fintype I] (v : I → A) : A := amp (Fintype.card I) • ∑ i, v i

variable {I : Type*} [Fintype I] {v : I → A} {p q : A}

lemma Frame.mean_init [Nonempty I] (h : Frame p v) : Initial p (mean v) := by
  refine ⟨h.proj,?_⟩
  rw [mean,star_smul,amp_star,smul_mul_assoc,mul_smul_comm,h.sum_sq,smul_smul,smul_smul,
    amp_scale Fintype.card_pos,one_smul]

lemma mean_mem {D : StarSubalgebra ℂ A} (h : ∀ i, v i ∈ D) : mean v ∈ D :=
  D.smul_mem (sum_mem fun i _ => h i) _

lemma mean_support (hq : ∀ i, q*v i = v i) : q*mean v = mean v := by
  rw [mean,mul_smul_comm,Finset.mul_sum]
  simp only [hq]

lemma mean_comm (h : ∀ i, Commute (v i) q) : Commute (mean v) q :=
  (Commute.sum_left _ _ _ (fun i _ => h i)).smul_left _

lemma ad_mean (β : Aut A) (v : I → A) : β (mean v) = mean (fun i => β (v i)) := by
  rw [mean,mean,map_smul,map_sum]

lemma mean_perm (e : Equiv.Perm I) (v : I → A) : mean (fun i => v (e i)) = mean v := by
  rw [mean,mean,Equiv.sum_comp]

omit [Fintype I] in
lemma moving_frame (p : A) (y : A) (h : Initial p y) (β : I → Aut A)
    (hp : ∀ i, β i p = p) {d : A} (hd : d*y=y) (ho : Orth fun i => β i d) :
    Frame p (fun i => β i y) := by
  have hs (i : I) : β i d * β i y = β i y := by rw [← map_mul,hd]
  exact ⟨h.proj,fun i => by rw [← map_star,← map_mul,h.init,hp],
    fun i j he => col_orth (ho.proj i) (ho.zero i j he) (hs i) (hs j)⟩

namespace Lamps

variable {F K : Subgroup N} [Fintype F] [Fintype K] (l : Lamps F) (s : System N A)
    (hF : F ≤ K) (hl : ∀ g, l.u g ∈ K)

include hF hl in
lemma symmetric_move {R Q y : A}
    (hQ : IsStarProjection Q) (hR' : ∀ x ∈ s.D K, Commute R x)
    (hQ' : ∀ x ∈ s.D K, Commute Q x) (hy : y ∈ s.C)
    (h : Initial (s.p K*R) y) (hd : l.d s * Q * y = y) :
    ∃ v ∈ s.C, Initial (s.p K*R) v ∧ (s.p K*Q)*v=v ∧ ∀ g ∈ F, Commute v (s.u g) := by
  let β (g : F) := Ad (s.unit g.val)
  have hc (g : F) : β g (s.p K) = s.p K :=
    ad_fix _ (s.p_comm K (s.memD (hF g.property))).symm
  have hr (g : F) : β g (s.p K*R) = s.p K*R := by
    rw [map_mul,hc,show β g R = R from ad_fix _ (hR' _ (s.memD (hF g.property))).symm]
  have hq (g : F) : β g (s.p K*Q) = s.p K*Q := by
    rw [map_mul,hc,show β g Q = Q from ad_fix _ (hQ' _ (s.memD (hF g.property))).symm]
  have hd' : l.d s * y = y := by
    calc
      _ = l.d s * (l.d s * Q * y) := by rw [hd]
      _ = y := by rw [← mul_assoc,← mul_assoc,(l.d_proj s).idem,hd]
  have hq' : s.p K * Q * y = y := by
    calc
      _ = s.p K * Q * (l.d s * Q * y) := by rw [hd]
      _ = y := by rw [← mul_assoc, (hQ' _ (l.d_mem s hl)).mul_mul_mul_comm,
        l.pd s hl,hQ.idem,hd]
  let w (g : F) := β g y
  have hf : Frame (s.p K*R) w := moving_frame _ _ h β hr hd' (l.d_orth s)
  refine ⟨mean w,mean_mem (fun g => ad_mem _ (s.mem _) hy),hf.mean_init,mean_support ?_,?_⟩
  · intro g
    have hh := congrArg (β g) hq'
    rw [map_mul,hq] at hh
    exact hh
  · intro x hx
    apply Commute.symm
    rw [commute_unitary_iff_star_right_conjugate (s.unit x)]
    change Ad (s.unit x) (mean w) = mean w
    rw [ad_mean]
    let a : F := ⟨x,hx⟩
    calc
      _ = mean (fun g => w (Equiv.mulLeft a g)) := by
        congr 1
        funext g
        change (Ad (s.unit x) * Ad (s.unit g.val)) y = Ad (s.unit (x*g.val)) y
        rw [← ad_product,ad_apply,ad_apply,map_mul]
      _ = _ := mean_perm _ _

end Lamps
end
end EW
