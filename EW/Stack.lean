module

public import EW.Backward

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section

variable {N : Type} [Group N] {A : Type*} [CStarAlgebra A]

variable {s : System N A} {E F : Subgroup N} {γ : Aut A} {k j : ℕ}
    {p q v : A} {R : ℕ → A}

def stack (γ : Aut A) (k j : ℕ) (v : A) :=
  mean (fun t : Fin j => (γ^(t.val*k)) v)

lemma stack_shift (γ : Aut A) (k j : ℕ) (v : A) :
    (γ^k) (stack γ k j v) - stack γ k j v =
      amp j • ((γ^(j*k)) v - v) := by
  let f (i : ℕ) := (γ^(i*k)) v
  have he (i : ℕ) : (γ^k) ((γ^(i*k)) v) = f (i+1) := by
    unfold f
    rw [← pow_act,add_comm,Nat.succ_mul]
  rw [stack,ad_mean,mean,mean,Fintype.card_fin,← smul_sub]
  congr 1
  simp only [he]
  change ((∑ t : Fin j, f (t.val+1)) - (∑ t : Fin j, f t.val)) = f j - v
  rw [Fin.sum_univ_eq_sum_range (fun t => f (t+1)),Fin.sum_univ_eq_sum_range f,
    ← Finset.sum_sub_distrib,Finset.sum_range_sub]
  simp [f]

lemma stack_close (γ : Aut A) (k j : ℕ) (hv : Initial q v) :
    ‖(γ^k) (stack γ k j v) - stack γ k j v‖ ≤ (Real.sqrt j)⁻¹ * 2 := by
  rw [stack_shift,norm_smul,amp_norm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (norm_sub_le _ _).trans (by rw [StarAlgEquiv.norm_map]; linarith [hv.norm_le])

lemma stack_comm (h : Backwards s E F γ (j*k)) (hc : Central s F v) {i : ℕ} (hi : i ≤ k) :
    Central s E ((γ^i) (stack γ k j v)) := by
  rw [stack,ad_mean]
  unfold mean
  apply Central.smul
  apply Central.sum
  intro t _
  rw [← pow_act]
  apply h.moves hc
  have hh := Nat.mul_le_mul_right k t.isLt
  rw [Nat.succ_mul] at hh
  omega

lemma stack_in (hs : s.Stable γ) (hv : v ∈ s.C) (k j : ℕ) : stack γ k j v ∈ s.C :=
  mean_mem fun _ => hs.iterate _ _ hv

lemma stack_init (h : Split s E γ (j*k) p q R) (hk : 0 < k) (hj : 0 < j) (hv : Initial q v)
    (hr : R 0*v=v) : Initial q (stack γ k j v) ∧ groupLevels R k j 0 * stack γ k j v = stack γ k j v := by
  have : Nonempty (Fin j) := ⟨⟨0,hj⟩⟩
  let f (t : Fin j) := γ^(t.val*k)
  have he (t : Fin j) : f t (R 0) = R (t.val*k+0) :=
    h.cycle.iterate (Nat.mul_lt_mul_of_pos_right t.isLt hk)
  have ho : Orth (fun t => f t (R 0)) := by
    simp only [he]
    exact h.cycle.rows hk
  have hf := moving_frame q v hv f (fun t => pow_fix γ h.fixed _) hr ho
  refine ⟨hf.mean_init,mean_support ?_⟩
  intro t
  change groupLevels R k j 0 * f t v = f t v
  have hh := congrArg (f t) hr
  rw [map_mul,he] at hh
  have hl : groupLevels R k j 0 * R (t.val*k+0) = R (t.val*k+0) :=
    (h.cycle.rows hk).sum_mul (Finset.mem_univ t)
  calc
    _ = groupLevels R k j 0 * (R (t.val*k+0) * f t v) := by rw [hh]
    _ = _ := by rw [← mul_assoc,hl,hh]

end
end EW
