module

public import EW.Rounds

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section

variable {N : Type} [Group N] {A : Type*} [CStarAlgebra A]

open Finset

structure Split (s : System N A) (E : Subgroup N) (γ : Aut A) (m : ℕ)
    (p q : A) (R : ℕ → A) : Prop where
  cycle : Round γ m R
  inside : ∀ i, R i ∈ s.C
  central : ∀ i, Central s E (R i)
  rem : IsStarProjection q
  rem_in : q ∈ s.C
  rem_comm : Central s E q
  fixed : γ q = q
  disjoint : ∀ i < m, R i * q = 0
  cover : q + ∑ i ∈ range m, R i = p

namespace Split
variable {s : System N A} {E : Subgroup N} {γ : Aut A} {p q : A} {R : ℕ → A}
    {m n : ℕ}

lemma group (h : Split s E γ (n*m) p q R) :
    Split s E γ m p q (groupLevels R m n) where
  cycle := h.cycle.group
  inside _ := sum_mem fun _ _ => h.inside _
  central _ := Central.sum fun _ _ => h.central _
  rem := h.rem
  rem_in := h.rem_in
  rem_comm := h.rem_comm
  fixed := h.fixed
  disjoint i hi := by
    rw [groupLevels,sum_mul]
    exact sum_eq_zero fun j _ => h.disjoint _ (block_lt j.isLt hi)
  cover := by rw [group_sum,h.cover]

lemma sum_fin (h : Split s E γ m p q R) : q + ∑ i : Fin m, R i.val = p := by
  rw [Fin.sum_univ_eq_sum_range,h.cover]

end Split

namespace Sweep
variable {s : System N A} {K E : Subgroup N} [Finite K] {β : Aut A} {M r : ℕ}
    {e v : ℕ → A} (h : Sweep s β K M r e v)
include h

omit [Finite K] in
lemma cyclic : Round (Ad h.C_unit * β) M e where
  orth := ⟨fun _ => h.ladder.proj _,fun i j he => h.ladder.ortho _ _ (by omega)
    (by omega) (fun hh => he (Fin.ext hh))⟩
  step := fun _ hi => h.C_cycle hi

lemma split (hE : E ≤ K) (hp : β (s.p K) = s.p K) :
    Split s E (Ad h.C_unit * β) M (s.p K) (s.p K * (1-∑ i ∈ range M, e i))
      (fun i => s.p K * e i) := by
  let γ := Ad h.C_unit * β
  let u := ∑ i ∈ range M, e i
  have hc : γ (s.p K) = s.p K := by
    rw [show γ = Ad h.C_unit * β from rfl,StarAlgEquiv.mul_apply,hp,
      ad_fix h.C_unit (h.C_center _ (s.p_mem K))]
  have hh (i : ℕ) : Commute (e i) (s.p K) := h.ladder.central i _ (s.p_mem K)
  have he (i : ℕ) : Central s E (e i) :=
    Central.smaller (show Central s K (e i) from h.ladder.central i) hE
  have hu : IsStarProjection u := by
    unfold u
    rw [← Fin.sum_univ_eq_sum_range]
    exact h.cyclic.orth.sum_proj _
  have hem : u ∈ s.C := sum_mem fun _ _ => h.ladder.inside _
  have hep : Central s E (s.p K) := fun _ hx => s.sub_comm K hE hx
  have hin := s.DC K (s.p_mem K)
  have heu : Central s E u := Central.sum fun _ _ => he _
  have hcp : Commute (s.p K) (1-u) :=
    (Commute.one_right _).sub_right (Commute.sum_right _ _ _ (fun i _ => (hh i).symm))
  refine ⟨⟨h.cyclic.orth.compress (s.p_proj K) (fun _ => hh _),?_⟩,
    fun _ => s.C.mul_mem hin (h.ladder.inside _),fun _ => hep.mul (he _),
    (s.p_proj K).mul hu.one_sub hcp,s.C.mul_mem hin (s.C.sub_mem s.C.one_mem hem),
    hep.mul (Central.one.sub heu),?_,?_,?_⟩
  · intro i hi
    change γ _ = _
    rw [map_mul,hc,h.cyclic.step i hi]
  · change γ _ = _
    rw [map_mul,hc,map_sub,map_one,h.cyclic.sum_fixed]
  · intro i hi
    have hh' : e i * u = e i := by
      unfold u
      rw [← Fin.sum_univ_eq_sum_range]
      exact h.cyclic.orth.mul_sum (i := ⟨i,hi⟩) (mem_univ _)
    change s.p K * e i * (s.p K * (1-u)) = 0
    rw [(hh i).mul_mul_mul_comm,mul_sub (e i),mul_one,hh',sub_self,mul_zero]
  · rw [← mul_sum,← mul_add,sub_add_cancel,mul_one]

end Sweep
end
end EW
