module

public import EW.Model
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section
open Subgroup

lemma finite_capture {G I : Type*} [Group G] [Finite I]
    (K : ℕ → Subgroup G) (hm : Monotone K) (f : I → G) (hf : ∀ i, ∃ n, f i ∈ K n) :
    ∃ n, ∀ i, f i ∈ K n := by
  choose v hv using hf
  let := Fintype.ofFinite I
  exact ⟨Finset.univ.sup v, fun i => hm (Finset.le_sup (f := v) (Finset.mem_univ i)) (hv i)⟩

namespace Stage

def σ : MulAut Q := MulAut.conj T

def level (n : ℕ) : Subgroup Q := (emb (2*n)).range.comap (σ^n).toMonoidHom

lemma level_mono : Monotone level := by
  apply monotone_nat_of_le_succ
  intro n x hx
  change (σ ^ n) x ∈ (emb (2*n)).range at hx
  change (σ ^ (n+1)) x ∈ (emb (2*(n+1))).range
  rw [pow_succ', MulAut.mul_apply]
  exact emb_mono (show 2*n+1 ≤ 2*(n+1) by omega) (emb_next hx)

def H : Subgroup Q := ⨆ n, level n

lemma mem_H (x : Q) : x ∈ H ↔ ∃ n, (σ^n) x ∈ (emb (2*n)).range :=
  Subgroup.mem_iSup_of_directed level_mono.directed_le

lemma emb_pow {n : ℕ} {x : Q} (hx : x ∈ (emb n).range) (m : ℕ) :
    (σ ^ m) x ∈ (emb (n+m)).range := by
  induction m with
  | zero => rw [pow_zero]; exact hx
  | succ m ih =>
    rw [pow_succ', MulAut.mul_apply]
    exact emb_next ih

lemma emb_le (n : ℕ) : (emb n).range ≤ H := by
  intro x hx
  exact (mem_H x).mpr ⟨n,by rw [two_mul]; exact emb_pow hx n⟩

lemma forward {x : Q} (hx : x ∈ H) : σ x ∈ H := by
  obtain ⟨n,hn⟩ := (mem_H x).mp hx
  refine (mem_H _).mpr ⟨n+1, ?_⟩
  rw [← MulAut.mul_apply, ← pow_succ, pow_succ', pow_succ' σ n, MulAut.mul_apply,
    MulAut.mul_apply]
  rw [show 2*(n+1) = 2*n+1+1 by omega]
  exact emb_next (emb_next hn)

lemma backward {x : Q} (hx : x ∈ H) : σ⁻¹ x ∈ H := by
  obtain ⟨n,hn⟩ := (mem_H x).mp hx
  refine (mem_H _).mpr ⟨n+1, ?_⟩
  rw [pow_succ, MulAut.mul_apply, MulAut.apply_inv_self]
  exact emb_mono (show 2*n ≤ 2*(n+1) by omega) hn

def α : MulAut H where
  toFun x := ⟨σ x.val, forward x.property⟩
  invFun x := ⟨σ⁻¹ x.val, backward x.property⟩
  left_inv x := Subtype.ext (MulAut.inv_apply_self Q σ x.val)
  right_inv x := Subtype.ext (MulAut.apply_inv_self Q σ x.val)
  map_mul' x y := Subtype.ext (map_mul σ x.val y.val)

def j (n : ℕ) : B n →* H :=
  (emb n).codRestrict H (fun x => emb_le n ⟨x,rfl⟩)

lemma j_inj (n : ℕ) : Function.Injective (j n) := fun _ _ h => emb_inj n (congrArg Subtype.val h)

@[simp] lemma j_step (n : ℕ) (x : B n) : j (n+1) (step n x) = j n x :=
  Subtype.ext (emb_step n x)

@[simp] lemma j_sh (n : ℕ) (x : B n) : j (n+1) (sh n x) = α (j n x) :=
  Subtype.ext (emb_sh n x)

lemma j_mono : Monotone (fun n => (j n).range) := by
  apply monotone_nat_of_le_succ
  rintro n _ ⟨x,rfl⟩
  exact ⟨step n x, j_step n x⟩

lemma j_next {n : ℕ} {x : H} (hx : x ∈ (j n).range) : α x ∈ (j (n+1)).range := by
  obtain ⟨a,rfl⟩ := hx
  exact ⟨sh n a, j_sh _ _⟩

lemma j_implement {n : ℕ} {x : H} (hx : x ∈ (j n).range) :
    α x = j (n+1) (t (n+1)) * x * (j (n+1) (t (n+1)))⁻¹ := by
  obtain ⟨a,rfl⟩ := hx
  rw [← j_sh, show sh n a = t (n+1)*step n a*(t (n+1))⁻¹ from rfl, map_mul, map_mul,
      map_inv, j_step]

lemma j_generate {n : ℕ} {P : Subgroup H} (h1 : ∀ a : B n, j n a ∈ P)
    (h2 : ∀ a : B n, α (j n a) ∈ P) (x : B (n+1)) : j (n+1) x ∈ P := by
  have ht := generation n (P.comap (j (n+1))) (fun a =>
    show j (n+1) (step n a) ∈ P by rw [j_step]; exact h1 _)
    (fun a => show j (n+1) (sh n a) ∈ P by rw [j_sh]; exact h2 _)
  exact (show x ∈ P.comap (j (n+1)) by rw [ht]; exact mem_top _)

lemma pow_coe (x : H) (n : ℕ) : ((α^n) x).val = (σ^n) x.val := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ', pow_succ' σ, MulAut.mul_apply, MulAut.mul_apply]
    exact congrArg σ ih

lemma into_positive {I : Type*} [Finite I] (f : I → H) :
    ∃ n : ℕ, ∀ i, (α^n) (f i) ∈ (j (2*n)).range := by
  obtain ⟨n,hn⟩ := finite_capture level level_mono (fun i => (f i).val)
    (fun i => (mem_H _).mp (f i).property)
  refine ⟨n, fun i => ?_⟩
  obtain ⟨y,hy⟩ := hn i
  exact ⟨y, Subtype.ext (hy.trans (pow_coe _ _).symm)⟩

lemma capture {I : Type*} [Finite I] (f : I → H) :
    ∃ n : ℕ, ∃ q : B n →* H, Function.Injective q ∧ ∀ i, f i ∈ q.range := by
  obtain ⟨n,hn⟩ := into_positive f
  let a := (α^n : MulAut H)
  refine ⟨2*n,a.symm.toMonoidHom.comp (j (2*n)),a.symm.injective.comp (j_inj _), fun i => ?_⟩
  obtain ⟨y,hy⟩ := hn i
  exact ⟨y, (congrArg a.symm hy).trans (a.symm_apply_apply _)⟩

lemma local_conj {I : Type*} [Finite I] (f : I → H) :
    ∃ a : H, ∀ i, α (f i) = a * f i * a⁻¹ := by
  obtain ⟨n,hn⟩ := into_positive f
  let b := j (2*n+1) (t (2*n+1))
  let a : MulAut H := α^n
  refine ⟨a.symm b, fun i => ?_⟩
  apply a.injective
  rw [map_mul, map_mul, map_inv, a.apply_symm_apply]
  have hcomm : a (α (f i)) = α (a (f i)) := by
    rw [← MulAut.mul_apply, ← MulAut.mul_apply, show a * α = α * a from
      (Commute.refl α).pow_left n]
  rw [hcomm]
  exact j_implement (hn i)

end Stage
end
end EW
