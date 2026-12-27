module

public import EW.TwoTowers
public import EW.Place
public import EW.Closing

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section

variable {N : Type} [Group N] {A : Type*} [CStarAlgebra A]

open Real
variable {s : System N A} {E F K : Subgroup N} {β γ : Aut A} {k j b r : ℕ}
    {p q v : A} {R : ℕ → A} {δ ε : ℝ}

lemma Split.join (h : Split s E γ (j*k) p q R) (hk : 0 < k) (hj : 0 < j)
    (hs : s.Stable γ) (hb : Backwards s E F γ (j*k))
    (hv : Initial q v) (hr : R 0*v=v) (hi : v ∈ s.C) (hc : Central s F v)
    (ha : CanAlign A δ ε) (hn : (Real.sqrt j)⁻¹ * 2 ≤ δ) :
    ∃ (w : A) (hw : w ∈ unitary A) (t : Rungs k → A),
      Central s E w ∧ ‖w-1‖ ≤ 2*(π/k)+ε ∧ DoubleCycle s E (Ad hw*γ) k p t := by
  obtain ⟨w,hw,P,u,he,hc',h'⟩ := h.place hk hj hs hb hv hr hi hc ha hn
  refine ⟨_,(unitary A).mul_mem h'.phase_unitary hw,Assembly.rungs P u q,h'.phase_center.mul hc',
    (perturb_bound h'.phase_unitary).trans (add_le_add h'.phase_near he),?_⟩
  rw [ad_product h'.phase_unitary hw,mul_assoc]
  exact h'.double

lemma DoubleCycle.transport {t : Rungs k → A} (h : DoubleCycle s E γ k p t)
    {d : A} (hd : d ∈ unitary A) (hi : d ∈ s.C) (hc : Central s E d)
    (hp : Commute d p) (he : β * Ad hd = Ad hd * γ) :
    DoubleCycle s E β k p (fun i => Ad hd (t i)) := by
  refine ⟨h.orth.map _,fun i => ad_mem _ hi (h.inside i),fun i => hc.ad hd (h.central i),?_,?_⟩
  · rw [← map_sum,h.total,ad_fix hd hp]
  · intro i
    change (β * Ad hd) (t i) = _
    rw [he,StarAlgEquiv.mul_apply,h.shift]

lemma Sweep.join [Finite K] {e a : ℕ → A} (h : Sweep s β K (b*(j*k)) r e a)
    (hE : E ≤ K) (hF : F ≤ K) (hp : β (s.p K) = s.p K)
    (hk : 0 < k) (hj : 0 < j) (hr : 0 < r) (hm : Move s K F (j*k) b e)
    (hs : s.Stable β) (hb : Backwards s E F β (j*k))
    (ha : CanAlign A δ ε) (hn : (Real.sqrt j)⁻¹ * 2 ≤ δ) :
    ∃ (w : A) (hw : w ∈ unitary A) (t : Rungs k → A),
      Central s E w ∧ ‖w-1‖ ≤ 2*(π/k)+ε+π/r ∧ DoubleCycle s E (Ad hw*β) k (s.p K) t := by
  obtain ⟨q,R,v,hi,hsp,hv,hv',hc⟩ := h.reserve hE hp (Nat.mul_pos hj hk) hm
  obtain ⟨u,hu,t,hc',hnear,ht⟩ := hsp.join hk hj (hs.twist h.C_unit h.C_mem)
    (hb.twist h.C_unit (h.C_center.smaller hF)) hv hv' hi hc ha hn
  obtain ⟨x,hx,hxc,he,hxn⟩ := h.close hr
  have hud := Unitary.map_mem (Ad h.D_unit) hu
  have hd := h.D_center.smaller hE
  refine ⟨_,(unitary A).mul_mem hud hx,_,(hd.ad h.D_unit hc').mul (hxc.smaller hE),
    (perturb_bound hud).trans (add_le_add ((twist_bound h.D_unit).le.trans hnear) hxn),
    ht.transport h.D_unit h.D_mem hd (h.D_center _ (s.p_mem K)) ?_⟩
  rw [ad_product hud hx,mul_assoc,mul_assoc,← mul_assoc (Ad hx) β,he,← mul_assoc,
    ← inv_action,mul_assoc]

end
end EW
