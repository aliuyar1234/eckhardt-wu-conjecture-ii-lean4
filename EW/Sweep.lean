module

public import EW.Disjoint

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section

variable {N : Type} [Group N] {A : Type*} [CStarAlgebra A]

variable {s : System N A} {β : Aut A} {K : Subgroup N} {M r : ℕ} {e v : ℕ → A}

def Central (s : System N A) (K : Subgroup N) (x : A) := ∀ y ∈ s.D K, Commute x y

namespace Central
variable {x y : A}
lemma mul (h : Central s K x) (h' : Central s K y) : Central s K (x*y) :=
  fun _ hz => (h _ hz).mul_left (h' _ hz)
lemma add (h : Central s K x) (h' : Central s K y) : Central s K (x+y) :=
  fun _ hz => (h _ hz).add_left (h' _ hz)
lemma sub (h : Central s K x) (h' : Central s K y) : Central s K (x-y) :=
  fun _ hz => (h _ hz).sub_left (h' _ hz)
lemma adj (h : Central s K x) : Central s K (star x) :=
  fun _ hz => (h _ ((s.D K).star_mem' hz)).star_left
lemma smul (h : Central s K x) (c : ℂ) : Central s K (c • x) :=
  fun _ hz => (h _ hz).smul_left c
lemma sum {I : Type*} {t : Finset I} {w : I → A} (h : ∀ i ∈ t, Central s K (w i)) :
    Central s K (∑ i ∈ t, w i) := fun _ hz => Commute.sum_left _ _ _ (fun i hi => h i hi _ hz)
lemma one : Central s K 1 := fun _ _ => Commute.one_left _
lemma unit (h : Central s K x) {g : N} (hg : g ∈ K) : Commute x (s.u g) := h _ (s.memD hg)
lemma smaller {L : Subgroup N} (h : Central s K x) (hl : L ≤ K) : Central s L x :=
  fun _ hy => h _ (coeff_mono s.u s.unit hl hy)
lemma ad (h : Central s K x) (hx : x ∈ unitary A) (h' : Central s K y) :
    Central s K (Ad hx y) := (h.mul h').mul h.adj
lemma of_group (h : ∀ g ∈ K, Commute x (s.u g)) : Central s K x :=
  fun _ hx => s.comm_D K h hx
end Central

structure Sweep (s : System N A) (β : Aut A) (K : Subgroup N) (M r : ℕ)
    (e v : ℕ → A) : Prop where
  ladder : Ladder s β K M r e
  small : r < M
  plane : ∀ i ≤ r, Plane (e i) (e (M+i)) (v i)
  shift : ∀ i, β (v i) = v (i+1)
  central : ∀ i ≤ r, Central s K (v i)
  inside : ∀ i, v i ∈ s.C

lemma Ladder.iterate (h : Ladder s β K M r e) (j i : ℕ) (hi : j+i ≤ M+r) :
    (β^i) (e j) = e (j+i) := by
  induction i with
  | zero => rw [pow_zero]; rfl
  | succ i ih => rw [pow_succ_act,ih (by omega),h.step _ (by omega),add_assoc]

lemma Ladder.sweep (h : Ladder s β K M r e) (hs : s.Stable β) (hm : r < M) :
    ∃ v, Sweep s β K M r e v := by
  obtain ⟨w,hw,hc⟩ := h.bridge
  let v (i : ℕ) := (β^i) (s.u w * e 0)
  have he (i : ℕ) (hi : i ≤ r) : (β^i) (e 0) = e i := by
    rw [h.iterate _ _ (by omega),zero_add]
  refine ⟨v,h,hm,fun i hi => ⟨?_,?_,h.ortho _ _ (by omega) (by omega) (by omega)⟩,
    fun i => (pow_succ_act _ _ _).symm,?_,fun i => hs.iterate i _ (s.C.mul_mem (s.mem w)
      (h.inside 0))⟩
  · have hh := (contract_unit (s.unit w) (h.proj 0)).map (β^i)
    rwa [he i hi] at hh
  · have hh := congrArg (β^i) ((range_unit (s.unit w) (h.proj 0)).trans hw)
    rwa [map_mul,map_star,h.iterate M i (by omega)] at hh
  · intro i hi
    unfold v
    rw [map_mul,he i hi]
    exact (Central.of_group (hc i hi)).mul (h.central i)

namespace Sweep
variable (h : Sweep s β K M r e v)
include h

lemma disjoint (i j : ℕ) (hi : i ≤ r) (hj : j ≤ r) (hne : i ≠ j) :
    (e i + e (M+i)) * (e j + e (M+j)) = 0 := by
  have hm := h.small
  rw [add_mul,mul_add,mul_add]
  simp only [h.ladder.ortho _ _ (by omega : i ≤ M+r) (by omega : j ≤ M+r) hne,
    h.ladder.ortho i (M+j) (by omega) (by omega) (by omega),
    h.ladder.ortho (M+i) j (by omega) (by omega) (by omega),
    h.ladder.ortho (M+i) (M+j) (by omega) (by omega) (by omega),zero_add]

end Sweep
end
end EW
