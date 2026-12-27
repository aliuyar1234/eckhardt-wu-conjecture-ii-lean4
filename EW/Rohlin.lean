module

public import EW.Cut
public import EW.Reduction
public import EW.Strings

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section

variable {N : Type} [Group N] {A : Type*} [CStarAlgebra A]

open Real
open scoped Classical

theorem System.rohlin (s : System N A) (hr : Rich N) (hs : Strings s.α) : s.Rohlin := by
  intro δ hd
  have he : 0 < δ/4 := by positivity
  obtain ⟨k,hk,hk'⟩ := choose_height he
  obtain ⟨η,hη,ha⟩ := canAlign A he
  obtain ⟨j,hj,hj'⟩ := choose_count hη
  refine ⟨k,hk,by linarith,?_⟩
  intro E hE
  obtain ⟨F,hF,hEF,hb⟩ := backward_group s hr E (j*k)
  obtain ⟨l⟩ := lamps_exist hr F
  obtain ⟨K,hK,hsim,z,hz,hFK,hl,hzin,hzc,hzf,hp⟩ := s.fixing hr F l
  let := Fintype.ofFinite K
  let := Fintype.ofFinite F
  let n := Fintype.card K * Fintype.card (Bits F) * (k+2)
  let b := n+k+1
  have hjk := Nat.mul_pos hj hk
  have hbk : k < b*(j*k) :=
    lt_of_lt_of_le (by unfold b; omega : k < b) (Nat.le_mul_of_pos_right _ hjk)
  obtain ⟨e,hlad,hm⟩ := s.open_ladder hr hs l hFK hl hz hzin hjk
    (by unfold b; omega : n ≤ b) (r := k)
  have hst := s.stable_twist hz hzin
  obtain ⟨v,hv⟩ := hlad.sweep hst hbk
  have hEK := hEF.trans hFK
  obtain ⟨w,hw,t,hc,hn,ht⟩ := hv.join hEK hFK hp hk hj hk hm hst (hb.twist hz hzc) ha hj'
  have hzE : z*s.p E = s.p E := by
    calc
      _ = z * (s.p F*s.p E) := by rw [s.p_mono E hEF]
      _ = _ := by rw [← mul_assoc,hzf,s.p_mono E hEF]
  refine ⟨t,ht.orth,ht.inside,ht.central,by rw [ht.total,s.p_mono E hEK],
    z,w,hz,hw,hzE,?_,by linarith,hc,ht.shift⟩
  rw [← (hzc.smaller hEF _ (s.p_mem E)).eq,hzE]

theorem Stage.rank [PartialOrder A] [StarOrderedRing A] {U : Stage.G →* A}
    {τ : A →ₗ[ℂ] ℂ} (ht : Tracial τ) (hd : Delta U τ) (hU : ∀ g, U g ∈ unitary A)
    (hden : Dense (Submodule.span ℂ (Set.range U) : Set A)) :
    RankLE A 1 :=
  Stage.rank_of_rohlin ht hd hU hden ((crossed U hU).rohlin Stage.rich Stage.strings)

end
end EW
