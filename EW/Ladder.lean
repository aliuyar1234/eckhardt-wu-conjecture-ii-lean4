module

public import EW.BitAction

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section

variable {N : Type} [Group N] {A : Type*} [CStarAlgebra A]

open Marker
open scoped Classical

structure Ladder (s : System N A) (β : Aut A) (K : Subgroup N) (M r : ℕ) (e : ℕ → A) : Prop where
  proj : ∀ i, IsStarProjection (e i)
  ortho : ∀ i j, i ≤ M+r → j ≤ M+r → i ≠ j → e i * e j = 0
  inside : ∀ i, e i ∈ s.C
  central : ∀ i x, x ∈ s.D K → Commute (e i) x
  step : ∀ i < M+r, β (e i) = e (i+1)
  bridge : ∃ w : N, Ad (s.unit w) (e 0) = e M ∧
    ∀ i ≤ r, ∀ x ∈ K, Commute ((β^i) (s.u w)) (s.u x)

def Move (s : System N A) (K F : Subgroup N) [Finite K] (a b : ℕ) (e : ℕ → A) : Prop :=
  ∃ v ∈ s.C, Initial (s.p K * (1 - ∑ i ∈ Finset.range (b*a), e i)) v ∧
    (s.p K * ∑ i ∈ stride a b, e i) * v = v ∧ ∀ g ∈ F, Commute v (s.u g)

namespace System
variable (s : System N A) (hr : Rich N) (hs : Strings s.α)

include hr hs in
lemma open_ladder {K F : Subgroup N} [Fintype F] [Fintype K] [IsSimpleGroup K]
    (l : Lamps F) (hF : F ≤ K) (hl : ∀ g, l.u g ∈ K)
    {z : A} (hz : z ∈ unitary A) (hz' : z ∈ s.C) {a b r : ℕ}
    (ha : 0 < a) (hb : Fintype.card K * Fintype.card (Bits F) * (r+2) ≤ b) :
    ∃ e : ℕ → A, Ladder s (Ad hz*s.θ) K (b*a) r e ∧ Move s K F a b e := by
  let m := b*a + r + 1
  let j := 4*m*(m+1)
  let X := Alphabet j
  let L := 2*Fintype.card X*(m+1)
  let n := 2*m+L
  let β := Ad hz*s.θ
  let d : Signs X := Signs.bit.pi (Fin j)
  have hn : m+L ≤ n := by unfold n; omega
  have hn' : 2*m ≤ n := by unfold n; omega
  have hm : 4*m*(m+1) ≤ Fintype.card X := by
    change j ≤ Fintype.card (Alphabet j)
    rw [alpha_card]
    exact Nat.lt_two_pow_self.le
  obtain ⟨H,hH,hK,hzH,hH'⟩ := s.buffer hr hz hz' K r
  obtain ⟨v,hv,hc,ht⟩ := hs.strings X n H
  have hi : Independent H v := ⟨hv,hc⟩
  let f := s.u.comp v
  have hu (x : Words X n) : f x ∈ unitary A := s.unit _
  let e := piece d f m L
  have hM : b*a ≤ m := by unfold m; omega
  refine ⟨e,⟨?_,?_,?_,?_,?_,?_⟩,?_⟩
  · intro i
    exact (d.pi (Fin n)).region_proj f hu _
  · intro i j hi hj he
    have h' : i < m := Nat.lt_succ_of_le hi
    have h'' : j < m := Nat.lt_succ_of_le hj
    exact (pieces_orth d f hu (l := m) (L := L)).zero ⟨i,h'⟩ ⟨j,h''⟩
      (fun hh => he (congrArg Fin.val hh))
  · intro i
    exact (d.pi (Fin n)).region_mem f (D := s.C) (fun _ => s.mem _) _
  · intro i
    exact FreeBits.region_comm (hi.smaller hK) s (d.pi (Fin n)) (event X n m L i)
  · intro i hh
    exact beta_event d s hi hz hzH ht (by omega : i+1+L ≤ n)
  · obtain ⟨w,hw,he⟩ := move_window d s hi hr (l := m) (by omega : b*a+L ≤ n)
    refine ⟨w,he,fun i hi x hx => commuted_by _ ?_⟩
    apply s.comm_D H _ (hH' i hi x hx)
    intro g hg
    rw [commute_iff_eq,← map_mul s.u,← map_mul s.u,(hw g hg).eq]
  · have hh := comparison X ha hb (show m = b*a+r+1 from rfl) hn hn' hm (le_refl L)
    have h := FreeBits.compare (hi.smaller hK) s (d.pi (Fin n)) hr l hF hl _ _ hh
    rw [region_remainder d hM,region_reserve d ha hM] at h
    exact h

end System
end
end EW
