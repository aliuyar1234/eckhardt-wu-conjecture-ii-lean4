module

public import EW.Cycles

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section

variable {N : Type} [Group N] {A : Type*} [CStarAlgebra A]

open Real

lemma ad_supported {z p x : A} (hz : z ∈ unitary A) (ha : z*p=p) (hb : p*z=p)
    (hx : p*x = x) (hy : x*p = x) : Ad hz x = x := by
  apply ad_fix hz
  calc
    z*x = z*(p*x) := by rw [hx]
    _ = x := by rw [← mul_assoc,ha,hx]
    _ = (x*p)*z := by rw [mul_assoc,hb,hy]
    _ = x*z := by rw [hy]

lemma ad_close {z x : A} (hz : z ∈ unitary A) (hx : ‖x‖ ≤ 1) :
    ‖x - Ad hz x‖ ≤ 2 * ‖z-1‖ := by
  have hh := ad_dist ((unitary A).one_mem) hz hx
  rwa [ad_apply,one_mul,star_one,mul_one,norm_sub_rev (1:A)] at hh

namespace System
variable {s : System N A} {P K L : Subgroup N} [Finite L]
    {b : P} {k : ℕ} {δ : ℝ} {r : Rungs k → A} {f : Rungs k → P →* A}
    (ht : s.Towers L k δ r) (hd : s.CycleData K P b k f)
    (hs : ∀ i g, s.Based L (f i g) ∧ s.Based L (s.θ (f i g)))

lemma align {x a : A} (ha : Commute a x) (hx : s.Based L x)
    {z : A} (hz : z ∈ unitary A) (hl : z*s.p L = s.p L) (hr : s.p L*z = s.p L) :
    Ad hz (a*(x-1)) = a*(x-1) := by
  apply ad_supported hz hl hr
  · rw [(ha.sub_right (Commute.one_right _)).eq,← mul_assoc,hx.2]
  · rw [mul_assoc,hx.right]

include ht hs in
lemma tower_comm (i : Rungs k) (g : P) : Commute (r i) (f i g) :=
  ht.central _ _ (hs i g).1.1

include hs in
lemma patch_move (hc : ∀ i g, Commute (r i) (f i g)) (g : P)
    {z w : A} (hz : z ∈ unitary A) (hw : w ∈ unitary A)
    (hl : z*s.p L = s.p L) (hr : s.p L*z = s.p L)
    (hW : ∀ x ∈ s.D L, Commute w x)
    (hshift : ∀ i, Ad hw (Ad hz (s.θ (r i))) = r (advance k i))
    (ho : Orth r) :
    Ad hw (s.θ (patch ho hc g)) =
      1 + ∑ i, r (advance k i) * (s.θ (f i g)-1) := by
  rw [patch_diff,map_add,map_one,map_sum,map_add,map_one,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hx := (hs i g).2
  have ha := permute_commute s.θ (hc i g)
  rw [map_mul,map_sub,map_one,← align ha hx hz hl hr,map_mul (Ad hz),map_mul (Ad hw),hshift,
    map_sub,map_one,hx.cut_fix hz hl hr,map_sub,map_one,ad_fix hw (hW _ hx.1)]

include ht hd hs in
lemma patch_bound (hδ : 0 < δ) (hk : 2*(π/k) ≤ δ) (g : P) :
    ‖s.θ (patch ht.orth (tower_comm ht hs) g) -
      patch ht.orth (tower_comm ht hs) (b*g*b⁻¹)‖ ≤ 3*δ := by
  obtain ⟨z,w,hz,hw,hl,hr,hn,hW,hshift⟩ := ht.move
  let c := tower_comm ht hs
  let φ := patch ht.orth c
  have hu : ‖s.θ (φ g)‖ ≤ 1 := by
    rw [StarAlgEquiv.norm_map]
    exact norm_unit_le (patch_unit ht.orth c (fun i a => (hd.cnj i a).unit) _)
  have he : ‖s.θ (φ g) - Ad hw (s.θ (φ g))‖ ≤ 2*δ :=
    (ad_close hw hu).trans (mul_le_mul_of_nonneg_left hn (by norm_num))
  have he' : ‖Ad hw (s.θ (φ g)) - φ (b*g*b⁻¹)‖ ≤ δ := by
    let y := b*g*b⁻¹
    have hh := Equiv.sum_comp (advance k) (fun i => r i*(f i y - 1))
    unfold φ
    rw [patch_move hs c g hz hw hl hr hW hshift,patch_diff,← hh,add_sub_add_left_eq_sub,
      ← Finset.sum_sub_distrib]
    simp only [← mul_sub,sub_sub_sub_cancel_right]
    apply (ht.orth.reindex (advance k).injective).bound hδ.le
    · exact fun i => (hd.bound i g).trans hk
    · exact fun i => (ht.central _ _ (hs i g).2.1).sub_right
        (ht.central _ _ (hs (advance k i) y).1.1)
  exact (norm_sub_le_norm_sub_add_norm_sub _ (Ad hw (s.θ (φ g))) _).trans
    ((add_le_add he he').trans (by linarith))

end System
end
end EW
