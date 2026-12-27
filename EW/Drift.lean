module

public import EW.Sweep

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section

variable {N : Type} [Group N] {A : Type*} [CStarAlgebra A]

open Real Finset
namespace Sweep
variable {s : System N A} {β : Aut A} {K : Subgroup N} {M r : ℕ} {e v : ℕ → A}

def angle (r i : ℕ) : ℝ := ((i:ℝ) - r) * (π/2) / r
def piece (M : ℕ) (e v : ℕ → A) (i : ℕ) (t : ℝ) := changeBy (e i) (e (M+i)) (v i) t
def C (M : ℕ) (e v : ℕ → A) := 1 + piece M e v 0 (π/2)
def D (M r : ℕ) (e v : ℕ → A) := 1 + ∑ i ∈ range r, piece M e v i (angle r i)

lemma angle_zero (hr : 0 < r) : angle r 0 = -(π/2) := by
  rw [angle,Nat.cast_zero,zero_sub,neg_mul,neg_div,mul_comm,
    mul_div_cancel_right₀ _ (by positivity : (r:ℝ) ≠ 0)]

lemma angle_end (r : ℕ) : angle r r = 0 := by simp [angle]

lemma angle_step (r i : ℕ) : angle r (i+1) - angle r i = π / 2 / r := by
  rw [angle,angle,Nat.cast_succ]; ring

variable (h : Sweep s β K M r e v)
include h

lemma C_unit : C M e v ∈ unitary A := (h.plane 0 (Nat.zero_le _)).rotation_unit _

lemma p_mem (i : ℕ) (t : ℝ) : piece M e v i t ∈ s.C :=
  change_mem (h.ladder.inside _) (h.ladder.inside _) (h.inside _) _

lemma p_center {i : ℕ} (hi : i ≤ r) (t : ℝ) : Central s K (piece M e v i t) :=
  fun _ hx => change_comm (h.ladder.central _ _ hx) (h.ladder.central _ _ hx)
    (h.central i hi _ hx) (h.central i hi _ ((s.D K).star_mem' hx)) t

lemma p_next {i : ℕ} (hi : i < r) (t : ℝ) :
    β (piece M e v i t) = piece M e v (i+1) t := by
  rw [piece,piece,change_map,h.ladder.step i (by omega),h.ladder.step (M+i) (by omega),
    h.shift,add_assoc]

lemma p_orth {i j : ℕ} (hi : i ≤ r) (hj : j ≤ r) (hne : i ≠ j) (t u : ℝ) :
    piece M e v i t * piece M e v j u = 0 :=
  zero_mul_meet (h.disjoint i j hi hj hne) ((h.plane i hi).right_change t)
    ((h.plane j hj).left_change u)

lemma C_center : Central s K (C M e v) := Central.one.add (h.p_center (Nat.zero_le _) _)

lemma C_mem : C M e v ∈ s.C := s.C.add_mem s.C.one_mem (h.p_mem _ _)

lemma D_unit : D M r e v ∈ unitary A :=
  parallel_unit (fun i hi => (h.plane i (mem_range.mp hi).le).rotation_unit _)
    (fun _ hi _ hj he => h.p_orth (mem_range.mp hi).le (mem_range.mp hj).le he _ _)

lemma D_center : Central s K (D M r e v) :=
  Central.one.add (Central.sum (fun _ hi => h.p_center (mem_range.mp hi).le _))

lemma D_mem : D M r e v ∈ s.C :=
  s.C.add_mem s.C.one_mem (sum_mem (fun _ _ => h.p_mem _ _))

lemma D_image :
    β (D M r e v) = 1 + ∑ i ∈ range r, piece M e v (i+1) (angle r i) := by
  rw [D,map_add,map_one,map_sum]
  exact congrArg (1 + ·) (sum_congr rfl fun _ hi => h.p_next (mem_range.mp hi) _)

lemma D_image_center : Central s K (β (D M r e v)) := by
  rw [h.D_image]
  exact Central.one.add (Central.sum (fun _ hi => h.p_center (mem_range.mp hi) _))

lemma C_cycle {i : ℕ} (hi : i < M) :
    (Ad h.C_unit * β) (e i) = e ((i+1)%M) := by
  rw [StarAlgEquiv.mul_apply,h.ladder.step i (by omega)]
  apply (ad_iff h.C_unit).mpr
  by_cases he : i+1 = M
  · rw [he,Nat.mod_self]
    exact (h.plane 0 (Nat.zero_le _)).exchange
  · have hi' : i+1 < M := by omega
    rw [Nat.mod_eq_of_lt hi']
    have hh : (e 0 + e (M+0)) * e (i+1) = 0 := by
      rw [add_mul,h.ladder.ortho _ _ (by omega) (by omega) (by omega),
        h.ladder.ortho _ _ (by omega) (by omega) (by omega),zero_add]
    have h' := h.plane 0 (Nat.zero_le _)
    have hh' := h'.support.orth_rev (h.ladder.proj _) hh
    rw [C,piece,add_mul,mul_add,one_mul,mul_one,h'.change_zero_left hh,h'.change_zero_right hh']

end Sweep
end
end EW
