module

public import EW.Stages

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW.Stage
open Subgroup
noncomputable section

abbrev Seq := (n : ℕ) → B n

def tails : Subgroup Seq where
  carrier := {x | ∃ n, ∀ m ≥ n, x m = 1}
  one_mem' := ⟨0,fun _ _ => rfl⟩
  mul_mem' := by
    rintro x y ⟨n,hx⟩ ⟨k,hy⟩
    exact ⟨max n k, fun m hm => by simp [hx m (by omega), hy m (by omega)]⟩
  inv_mem' := by
    rintro x ⟨n,hx⟩
    exact ⟨n, fun m hm => by simp [hx m hm]⟩

instance tails_normal : tails.Normal where
  conj_mem := by
    rintro x ⟨n,hx⟩ g
    exact ⟨n, fun m hm => by simp [hx m hm]⟩

abbrev Q := Seq ⧸ tails

def proj : Seq →* Q := QuotientGroup.mk' tails

lemma proj_eq (x y : Seq) : proj x = proj y ↔ ∃ n, ∀ m ≥ n, x m = y m := by
  rw [show (proj x = proj y) ↔ x⁻¹*y ∈ tails from QuotientGroup.eq]
  change (∃ n, ∀ m ≥ n, (x m)⁻¹*y m = 1) ↔ _
  simp only [inv_mul_eq_one]

def coords (n : ℕ) : B n →* Seq :=
  MonoidHom.pi (fun m => if h : n ≤ m then inc h else 1)

lemma coord_apply {n m : ℕ} (h : n ≤ m) (x : B n) : coords n x m = inc h x := by
  change (if h : n ≤ m then inc h else 1) x = inc h x
  rw [dite_eq_left h]

def emb (n : ℕ) : B n →* Q := proj.comp (coords n)
def T : Q := proj t

lemma emb_inj (n : ℕ) : Function.Injective (emb n) := by
  intro x y he
  obtain ⟨k,hk⟩ := (proj_eq (coords n x) (coords n y)).mp he
  have hh := hk (max n k) (le_max_right _ _)
  rw [coord_apply (le_max_left n k),coord_apply (le_max_left n k)] at hh
  exact inc_inj _ hh

lemma emb_step (n : ℕ) (x : B n) : emb (n+1) (step n x) = emb n x := by
  apply (proj_eq _ _).mpr
  exact ⟨n+1,fun m hm => by rw [coord_apply hm, coord_apply (Nat.le_of_succ_le hm), inc_step]⟩

lemma emb_sh (n : ℕ) (x : B n) : emb (n+1) (sh n x) = T * emb n x * T⁻¹ := by
  unfold T emb
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, ← map_inv, ← map_mul, ← map_mul, proj_eq]
  refine ⟨n+1,fun m hm => ?_⟩
  simp only [Pi.mul_apply,Pi.inv_apply,coord_apply hm,coord_apply (Nat.le_of_succ_le hm)]

  exact inc_sh hm x

lemma emb_mono : Monotone (fun n => (emb n).range) := by
  apply monotone_nat_of_le_succ
  rintro n _ ⟨x,rfl⟩
  exact ⟨step n x, emb_step n x⟩

lemma emb_next {n : ℕ} {x : Q} (hx : x ∈ (emb n).range) :
    T * x * T⁻¹ ∈ (emb (n+1)).range := by
  obtain ⟨a,rfl⟩ := hx
  exact ⟨sh n a, emb_sh n a⟩

lemma emb_gen {n : ℕ} {P : Subgroup Q} (h1 : ∀ a : B n, emb n a ∈ P)
    (h2 : ∀ a : B n, T * emb n a * T⁻¹ ∈ P) (x : B (n+1)) :
    emb (n+1) x ∈ P := by
  have ht := generation n (P.comap (emb (n+1))) (fun a =>
    show emb (n+1) (step n a) ∈ P by rw [emb_step]; exact h1 _)
    (fun a => show emb (n+1) (sh n a) ∈ P by rw [emb_sh]; exact h2 _)
  exact (show x ∈ P.comap (emb (n+1)) by rw [ht]; exact mem_top _)

end
end EW.Stage
