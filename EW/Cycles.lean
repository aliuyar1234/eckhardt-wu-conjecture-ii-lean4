module

public import EW.Path

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section

variable {N : Type} [Group N] {A : Type*} [CStarAlgebra A]

open Real

abbrev Rungs (k : ℕ) := Fin k ⊕ Fin (k+1)
def advance (k : ℕ) : Equiv.Perm (Rungs k) := Equiv.sumCongr (finRotate k) (finRotate (k+1))

lemma rotate_cases {k : ℕ} (i : Fin k) :
    (finRotate k i).val = i.val+1 ∨ (finRotate k i).val = 0 ∧ i.val+1 = k := by
  obtain _|k := k
  · exact Fin.elim0 i
  rw [finRotate_apply,Fin.val_add_one]
  split
  · rename_i h; subst i; exact Or.inr ⟨rfl,rfl⟩
  · exact Or.inl rfl

namespace System

variable {s : System N A} {P K : Subgroup N} {b : P} {k : ℕ}

lemma Path.rotate {m : ℕ} {f : ℕ → P →* A} (h : s.Path K P b m f)
    (i : Fin m) (g : P) :
    ‖s.θ (f i.val g) - f (finRotate m i).val (b*g*b⁻¹)‖ ≤ 2*(π / m) := by
  have he := h.2.2.2 i.val g
  rcases rotate_cases i with h'|⟨h',hl⟩
  · rwa [h']
  · rw [hl,h.2.1] at he
    rwa [h']

structure CycleData (s : System N A) (K P : Subgroup N) (b : P) (k : ℕ)
    (f : Rungs k → P →* A) : Prop where
  cnj : ∀ i g, s.Conjugate (f i g)
  keep : ∀ i (g : P), g.val ∈ K → f i g = s.u g.val
  bound : ∀ i g, ‖s.θ (f i g) - f (advance k i) (b*g*b⁻¹)‖ ≤ 2*(π / k)

lemma cycles (s : System N A) (hr : Rich N) (K : Subgroup N) [Finite K] (hk : 0 < k) :
    ∃ (P : Subgroup N) (_ : Finite P) (_ : K ≤ P) (b : P) (f : Rungs k → P →* A),
      s.CycleData K P b k f := by
  obtain ⟨P,hP,hK,b,hb⟩ := hr.long_implement s.α K (k+1)
  have hp : Plan s.α K P b (k+1) := ⟨hK,hb⟩
  obtain ⟨a,ha⟩ := s.path_exists hr hp hk (by omega)
  obtain ⟨d,hd⟩ := s.path_exists hr hp (show 0 < k+1 by omega) le_rfl
  refine ⟨P,hP,hK,b,Sum.elim (fun i => a i.val) (fun i => d i.val),⟨?_,?_,?_⟩⟩
  · rintro (i|i) g
    · exact ha.1 i.val g
    · exact hd.1 i.val g
  · rintro (i|i) g hg
    · exact ha.2.2.1 i.val i.isLt.le g hg
    · exact hd.2.2.1 i.val i.isLt.le g hg
  · rintro (i|i) g
    · exact ha.rotate i g
    · exact (hd.rotate i g).trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
        Real.pi_pos.le (by positivity) (by exact_mod_cast Nat.le_succ k)) (by norm_num))

structure Towers (s : System N A) (L : Subgroup N) [Finite L]
    (k : ℕ) (δ : ℝ) (r : Rungs k → A) : Prop where
  orth : Orth r
  inside : ∀ i, r i ∈ s.C
  central : ∀ i x, x ∈ s.D L → Commute (r i) x
  cover : (∑ i, r i) * s.p L = s.p L
  move : ∃ (z w : A) (hz : z ∈ unitary A) (hw : w ∈ unitary A),
    z*s.p L = s.p L ∧ s.p L*z = s.p L ∧ ‖w-1‖ ≤ δ ∧
    (∀ x ∈ s.D L, Commute w x) ∧
    ∀ i, Ad hw (Ad hz (s.θ (r i))) = r (advance k i)

def Rohlin (s : System N A) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ k : ℕ, 0 < k ∧ 2*(π / k) ≤ δ ∧
    ∀ (L : Subgroup N) [Finite L], ∃ r, s.Towers L k δ r

end System
end
end EW
