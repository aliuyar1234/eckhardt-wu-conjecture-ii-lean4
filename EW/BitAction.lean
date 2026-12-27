module

public import EW.Twist

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section

variable {N : Type} [Group N] {A : Type*} [CStarAlgebra A]

namespace Marker
variable {X : Type} [CommGroup X] [Fintype X] (d : Signs X)
    {n l L i j M : ℕ} (s : System N A) {v : Words X n →* N}
    {K : Subgroup N} (h : Independent K v)

omit [Fintype X] in
include h in
lemma bit_comm (y : Words X n) {x : A} (hx : x ∈ s.D K) : Commute (s.u (v y)) x := by
  apply s.comm_D K _ hx
  intro g hg
  rw [commute_iff_eq,← map_mul s.u,← map_mul s.u,(h.central g hg y).eq]

include h in
lemma beta_event {z : A} (hz : z ∈ unitary A) (hz' : z ∈ s.D K)
    (ht : ∀ i j : Fin n, j.val = i.val+1 → ∀ a : X, s.α (v (Pi.mulSingle i a)) = v (Pi.mulSingle j a))
    (hi : i+1+L ≤ n) : (Ad hz*s.θ) (piece d (s.u.comp v) l L i) = piece d (s.u.comp v) l L (i+1) := by
  apply window_map _ _ _ (by omega) hi
  intro a ha b
  rw [StarAlgEquiv.mul_apply,MonoidHom.comp_apply,s.act,
    ht _ (⟨i+1+a,by omega⟩ : Fin n) (by dsimp; omega),ad_fix hz (bit_comm s h _ hz').symm]
  rfl

include h in
lemma move_window [Finite K] (hr : Rich N) (hm : M + L ≤ n) :
    ∃ w : N, (∀ a ∈ K, Commute w a) ∧
      Ad (s.unit w) (piece d (s.u.comp v) l L 0) = piece d (s.u.comp v) l L M := by
  let e := finRotate n ^ M
  obtain ⟨w,hw,he⟩ := h.implement hr (reorder e)
  refine ⟨w,hw,window_map d _ _ (by omega) hm ?_⟩
  intro i hi a
  let j : Fin n := ⟨0+i,by omega⟩
  have h' : e j = (⟨M+i,by omega⟩ : Fin n) := Fin.ext (by
    rw [show e = finRotate n^M from rfl,rot_pow _ _ (by dsimp [j]; omega)]; simp [j])
  rw [MonoidHom.comp_apply,ad_group s.unit,he,reorder_single,h']
  rfl

variable [DecidableEq X]

lemma region_levels {t : Finset ℕ} (ht : ∀ i ∈ t, i < l) (f : Words X n →* A) :
    (d.pi (Fin n)).region f (levels X n l L t) = ∑ i ∈ t, piece d f l L i := by
  unfold Signs.region levels
  exact Finset.sum_biUnion (disjoint_events X n L ht)

lemma region_remainder (hM : M ≤ l) (f : Words X n →* A) :
    (d.pi (Fin n)).region f (remainder X n l L M) = 1 - ∑ i ∈ Finset.range M, piece d f l L i := by
  rw [← region_levels d (fun i hi => (Finset.mem_range.mp hi).trans_le hM)]
  symm
  apply sub_eq_of_eq_add'
  rw [Signs.region,Signs.region,remainder,Finset.sum_add_sum_compl,Signs.atom_sum]

lemma region_reserve {a b : ℕ} (ha : 0 < a) (hm : b*a ≤ l) (f : Words X n →* A) :
    (d.pi (Fin n)).region f (reserve X n l L a b) = ∑ i ∈ stride a b, piece d f l L i :=
  region_levels d (fun i hi => (stride_lt ha i hi).trans_le hm) f

end Marker
end
end EW
