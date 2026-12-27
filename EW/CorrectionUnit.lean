module

public import EW.Align

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section

variable {N : Type} [Group N] {A : Type*} [CStarAlgebra A]

variable {s : System N A} {E : Subgroup N}

def CanAlign (A : Type*) [CStarAlgebra A] (δ ε : ℝ) : Prop :=
  ∀ x y p q : A, IsStarProjection p → q*p=0 → Initial q x → Initial q y →
    p*x=x → p*y=y → ‖x-y‖ ≤ δ →
    ∃ (w : A) (hw : w ∈ unitary A), ‖w-1‖ ≤ ε ∧ Ad hw y = x ∧ Commute w p ∧
      (∀ a, a*p=0 → p*a=0 → Commute w a) ∧
      ∀ a, Commute (align x y) a → Commute (star (align x y)) a → Commute w a

lemma canAlign (A : Type*) [CStarAlgebra A] {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ CanAlign A δ ε := by
  let := CStarAlgebra.spectralOrder A
  let := CStarAlgebra.spectralOrderedRing A
  obtain ⟨r,hr,h⟩ := polar_delta A he
  refine ⟨r/3,by positivity,?_⟩
  intro x y p q hp ho hx hy hx' hy' hn
  obtain ⟨hu,hw⟩ := h (align x y) ((align_delta hx hy).trans_lt (by linarith))
  refine ⟨polar (align x y),polar_unit hu,hw.le,?_,?_,?_,fun _ => polar_commute hu⟩
  · rw [ad_iff]
    exact polar_move hu (align_intertwine ho hx hy hx' hy') (by rw [align_star]; exact align_intertwine ho hy hx hy' hx')
  · exact polar_commute hu (align_commute hp hx' hy')
      (by rw [align_star]; exact align_commute hp hy' hx')
  · intro a ha ha'
    exact polar_commute hu (align_outside hp hx' hy' ha ha')
      (by rw [align_star]; exact align_outside hp hy' hx' ha ha')

structure Assembly (s : System N A) (E : Subgroup N) (γ : Aut A) (k : ℕ)
    (p q : A) (P v : Fin k → A) : Prop where
  proj : IsStarProjection q
  orth : Orth P
  rem : ∀ i, P i*q = 0
  cover : q + ∑ i, P i = p
  fixed : γ q = q
  cycle : ∀ i, γ (P i) = P (finRotate k i)
  init : ∀ i, Initial q (v i)
  support : ∀ i, P i * v i = v i
  shift : ∀ i, γ (v i) = v (finRotate k i)
  q_in : q ∈ s.C
  q_c : Central s E q
  p_in : ∀ i, P i ∈ s.C
  p_c : ∀ i, Central s E (P i)
  v_in : ∀ i, v i ∈ s.C
  v_c : ∀ i, Central s E (v i)

namespace Split
variable {γ : Aut A} {k : ℕ} {p q : A} {P : ℕ → A} (h : Split s E γ k p q P)
include h

lemma adjusted (hk : 0 < k) {V : A} (hi : Initial q V) (hs : P 0*V = V)
    (hC : ∀ i ≤ k, Central s E ((γ^i) V)) (hD : ∀ i < k, (γ^i) V ∈ s.C)
    {δ ε : ℝ} (ha : CanAlign A δ ε) (hn : ‖(γ^k) V-V‖ ≤ δ) :
    ∃ (w : A) (hw : w ∈ unitary A), ‖w-1‖ ≤ ε ∧ Central s E w ∧
      Assembly s E (Ad hw*γ) k p q (fun i => P i.val) (fun i => (γ^i.val) V) := by
  let v (i : ℕ) := (γ^i) V
  have iv (i : ℕ) : Initial q (v i) := by
    have hh := hi.map (γ^i)
    rw [pow_fix _ h.fixed] at hh
    exact hh
  have sup (i : ℕ) (hi' : i < k) : P i * v i = v i := by
    have hh := congrArg (γ^i) hs
    rw [map_mul,h.cycle.iterate hi'] at hh
    exact hh
  have last : P 0 * v k = v k := by
    have hh := congrArg (γ^k) hs
    rw [map_mul,h.cycle.last hk] at hh
    exact hh
  have hp := h.cycle.proj hk
  have ho := h.disjoint 0 hk
  have hq := hp.orth_rev h.rem ho
  obtain ⟨w,hw,hwn,hwy,hwp,hwo,hwc⟩ := ha V (v k) (P 0) q hp hq hi (iv k) hs last
    (by rw [norm_sub_rev]; exact hn)
  have hc : Central s E V := by simpa only [pow_zero,StarAlgEquiv.one_apply] using hC 0 (Nat.zero_le _)
  have hd := hc.aligned (hC k le_rfl)
  have cp (i : Fin k) : Commute w (P i.val) := by
    by_cases h0 : i.val = 0
    · rwa [h0]
    exact hwo _ (h.cycle.zero i.isLt hk h0) (h.cycle.zero hk i.isLt (Ne.symm h0))
  refine ⟨w,hw,hwn,fun a hx => hwc a (hd a hx) (hd.adj a hx),
    ⟨h.rem,h.cycle.orth,fun i => h.disjoint _ i.isLt,h.sum_fin,?_,?_,fun i => iv _,
      fun i => sup _ i.isLt,?_,h.rem_in,h.rem_comm,fun _ => h.inside _,fun _ => h.central _,
      fun i => hD _ i.isLt,fun i => hC _ i.isLt.le⟩⟩
  · rw [StarAlgEquiv.mul_apply,h.fixed,ad_fix hw (hwo q hq ho)]
  · intro i
    rw [StarAlgEquiv.mul_apply,h.cycle.on_fin,ad_fix hw (cp _)]
  · intro i
    rw [StarAlgEquiv.mul_apply,← pow_succ_act]
    rcases rotate_cases i with h'|⟨h',hl⟩
    · rw [h']
      have hj : i.val+1 < k := by have := (finRotate k i).isLt; omega
      exact ad_fix hw (hwo _ (zero_mul_meet hq (iv _).right hp.idem)
        (zero_mul_meet (h.cycle.zero hk hj (by omega)) hp.idem (sup _ hj)))
    · rw [h',hl,pow_zero,StarAlgEquiv.one_apply]
      exact hwy

end Split
end
end EW
