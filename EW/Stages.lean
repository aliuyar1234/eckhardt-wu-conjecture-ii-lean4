module

public import EW.Expand
public import Mathlib.GroupTheory.QuotientGroup.Basic

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section
open Subgroup

structure Stage where
  carrier : Type
  [grp : Group carrier]
  [fin : Fintype carrier]
  [dec : DecidableEq carrier]
  large : 16 ≤ Fintype.card carrier
  even : Even (Fintype.card carrier)

attribute [instance] Stage.grp Stage.fin Stage.dec
instance : CoeSort Stage Type := ⟨Stage.carrier⟩

namespace Stage
def start : Stage where
  carrier := alternatingGroup (Fin 5)
  large := by rw [card_alternatingGroup, Fintype.card_fin]; decide
  even := by rw [card_alternatingGroup, Fintype.card_fin]; decide

@[reducible] def next (s : Stage) : Stage where
  carrier := Next s
  large := by
    have hs := s.large
    exact (hs.trans (Nat.le_mul_of_pos_left (Fintype.card s) (by omega))).trans next_big
  even := next_even s.even

theorem data_exists (s : Stage) : Nonempty (Device s) := by
  obtain ⟨b,c,h⟩ := goodPair_exists s.large
  obtain ⟨g,hg⟩ := turn_exists s.large s.even
  exact ⟨⟨s.even,b,c,g,h,hg⟩⟩

def gadget (s : Stage) : Device s := Classical.choice s.data_exists

@[reducible] def stage (n : ℕ) : Stage := Nat.rec start (fun _ s => s.next) n

abbrev B (n : ℕ) := Next (stage n)
abbrev step (n : ℕ) : B n →* B (n+1) := reg (B n)
abbrev sw (n : ℕ) : B (n+1) := (stage n).gadget.switches

lemma big (n : ℕ) : 16 ≤ Fintype.card (B n) := (stage n).next.large
lemma grows (n : ℕ) : Fintype.card (B n) < Fintype.card (B (n+1)) :=
  lt_of_lt_of_le (Nat.lt_mul_self_iff.mpr (by have := big n; omega)) next_big

lemma lower (n : ℕ) : n+16 ≤ Fintype.card (B n) := by
  induction n with
  | zero => exact big 0
  | succ n ih => have := grows n; omega

lemma simple (n : ℕ) : IsSimpleGroup (B n) := by
  apply alternatingGroup.isSimpleGroup
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]
  have := (stage n).large
  omega

def t (n : ℕ) : B n := Nat.rec (motive := fun k => B k) 1 (fun k a => step k a * sw k) n

def sh (n : ℕ) : B n →* B (n+1) :=
  (MulAut.conj (t (n+1))).toMonoidHom.comp (step n)

lemma central_reg (s : Stage) (x : s) :
    Commute s.gadget.switches (reg (Next s) (reg s x)) := s.gadget.central _ (reg_deck x)

lemma commute_step (n : ℕ) (x : B n) :
    sh (n+1) (step n x) = step (n+1) (sh n x) := by
  have hx : step n x ∈ deck (stage (n+1)) := ⟨fun _ => rfl,x,fun _ _ _ => rfl⟩
  have hh := (stage (n+1)).gadget.central (step n x) hx
  change t (n+2) * step (n+1) (step n x) * (t (n+2))⁻¹ =
    step (n+1) (t (n+1) * step n x * (t (n+1))⁻¹)
  rw [show t (n+2) = step (n+1) (t (n+1)) * sw (n+1) from rfl, mul_inv_rev,
    mul_assoc (step (n+1) (t (n+1)))]
  unfold sw step
  rw [hh.eq]
  simp only [map_mul, map_inv, mul_assoc, mul_inv_cancel_left]

lemma generation (n : ℕ) (M : Subgroup (B (n+1)))
    (h1 : ∀ x, step n x ∈ M) (h2 : ∀ x, sh n x ∈ M) : M = ⊤ := by
  apply (stage n).gadget.generate M h1
  intro x
  have hh := M.mul_mem (M.mul_mem (M.inv_mem (h1 (t n))) (h2 x)) (h1 (t n))
  change (step n (t n))⁻¹ * ((step n (t n) * sw n) * step n x *
    (step n (t n) * sw n)⁻¹) * step n (t n) ∈ M at hh
  change sw n * step n x * (sw n)⁻¹ ∈ M
  simpa only [mul_inv_rev, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using hh

def inc {n m : ℕ} (h : n ≤ m) : B n →* B m :=
  Nat.leRec (motive := fun m _ => B n →* B m) (MonoidHom.id _) (fun {k} _ f => (step k).comp f) h

@[simp] lemma inc_refl {n : ℕ} (x : B n) : inc le_rfl x = x := by rw [inc, Nat.leRec_self]; rfl

lemma inc_succ {n m : ℕ} (h : n ≤ m) (x : B n) :
    inc (Nat.le_succ_of_le h) x = step m (inc h x) := by
  unfold inc
  rw [Nat.leRec_succ _ _ h]
  rfl

lemma inc_inj {n m : ℕ} (h : n ≤ m) : Function.Injective (inc h) := by
  induction m, h using Nat.le_induction with
  | base => exact fun x y h => by simpa using h
  | succ m hm ih =>
    intro x y he
    rw [inc_succ hm, inc_succ hm] at he
    exact ih (reg_inj _ he)

lemma inc_step {n m : ℕ} (h : n+1 ≤ m) (x : B n) :
    inc h (step n x) = inc (Nat.le_of_succ_le h) x := by
  induction m, h using Nat.le_induction with
  | base => rw [inc_refl, inc_succ (le_refl n), inc_refl]
  | succ m hm ih =>
    rw [inc_succ hm, inc_succ (Nat.le_of_succ_le hm), ih]

lemma inc_sh {n m : ℕ} (h : n+1 ≤ m) (x : B n) :
    inc h (sh n x) = t m * inc (Nat.le_of_succ_le h) x * (t m)⁻¹ := by
  induction m, h using Nat.le_induction with
  | base => rw [inc_refl, inc_succ (le_refl n), inc_refl]; rfl
  | succ m hm ih =>
    obtain _ | m := m
    · omega
    rw [inc_succ hm, ih]
    let h' := Nat.le_of_succ_le_succ hm
    rw [inc_succ (Nat.le_succ_of_le h'), inc_succ h']
    exact (commute_step m (inc h' x)).symm

end Stage
end
end EW
