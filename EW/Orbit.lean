module

public import EW.Limit
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.Group.Pointwise.Set.Finite

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section
open Subgroup
open scoped Pointwise

lemma finite_powers {G : Type} [Group G] {s : Set G} (hs : s.Finite) (n : ℕ) :
    (s^n).Finite := by
  induction n with
  | zero => rw [pow_zero]; exact Set.finite_singleton 1
  | succ n ih => rw [pow_succ]; exact ih.mul hs

namespace Stage

lemma orbit_gen {P : Subgroup H} (n : ℕ)
    (h : ∀ i ≤ n, ∀ b : B 0, (α^i) (j 0 b) ∈ P) : (j n).range ≤ P := by
  induction n generalizing P with
  | zero =>
    rintro _ ⟨x,rfl⟩
    simpa using h 0 le_rfl x
  | succ n ih =>
    rintro _ ⟨x,rfl⟩
    apply j_generate _ _ x
    · exact fun a => ih (P := P) (fun i hi => h i (by omega)) ⟨a,rfl⟩
    · have h' : (j n).range ≤ P.comap α.toMonoidHom := by
        apply ih
        intro i hi b
        change α ((α^i) _) ∈ P
        rw [← MulAut.mul_apply, ← pow_succ']
        exact h (i+1) (by omega) b
      exact fun a => h' ⟨a,rfl⟩

lemma orbit_mem (n : ℕ) (b : B 0) : (α^n) (j 0 b) ∈ (j n).range := by
  induction n with
  | zero => rw [pow_zero]; exact ⟨b,rfl⟩
  | succ n ih => rw [pow_succ',MulAut.mul_apply]; exact j_next ih

lemma strict (n : ℕ) : ¬ (j (n+1)).range ≤ (j n).range := by
  intro h
  have hh (x : B (n+1)) : ∃ y : B n, j n y = j (n+1) x := h ⟨x,rfl⟩
  choose f hf using hh
  have hi : Function.Injective f := by
    intro x y he
    apply j_inj (n+1)
    rw [← hf, ← hf, he]
  exact (grows n).not_ge (Fintype.card_le_of_injective f hi)

lemma finiteMax {I : Type} [Finite I] (v : I → ℕ) : ∃ m, ∀ b, v b ≤ m := by
  let := Fintype.ofFinite I
  exact ⟨Finset.univ.sup v,fun i => Finset.le_sup (f := v) (Finset.mem_univ i)⟩

lemma escape : ∃ b : B 0, ∀ n : ℕ, (α^(n+1)) (j 0 b) ∉ (j n).range := by
  by_contra! h
  choose k hk using h
  have hp (b : B 0) (n : ℕ) (hn : k b ≤ n) : (α^(n+1)) (j 0 b) ∈ (j n).range := by
    induction n, hn using Nat.le_induction with
    | base => exact hk b
    | succ n _ ih =>
      rw [pow_succ', MulAut.mul_apply]
      exact j_next ih
  obtain ⟨m,hm⟩ := finiteMax k
  apply strict m
  apply orbit_gen
  intro i hi b
  rcases Nat.eq_or_lt_of_le hi with rfl | hl
  · exact hp b m (hm b)
  · exact j_mono (Nat.le_of_lt_succ hl) (orbit_mem i b)

lemma orbit_generates (P : Subgroup H) (h0 : ∀ b : B 0, j 0 b ∈ P)
    (ha : ∀ x : H, x ∈ P ↔ α x ∈ P) : P = ⊤ := by
  have hp (n : ℕ) (x : H) : x ∈ P ↔ (α^n) x ∈ P := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', MulAut.mul_apply]
      exact ih.trans (ha _)
  apply eq_top_iff.mpr
  intro x _
  obtain ⟨n,hn⟩ := into_positive (fun _ : Unit => x)
  exact (hp n x).mpr (orbit_gen (P := P) (2*n) (fun i _ b => (hp i _).mp (h0 b)) (hn ()))

lemma escape_nontrivial {b : B 0} (hb : ∀ n : ℕ, (α^(n+1)) (j 0 b) ∉ (j n).range) :
    j 0 b ≠ 1 := by
  intro h
  exact hb 0 (by rw [h,map_one]; exact (j 0).range.one_mem)

def prefixes (b : B 0) : ℕ → Set H :=
  Nat.rec (motive := fun _ => Set H) {1} (fun n t => t ∪ (fun x => x * (α^n) (j 0 b)) '' t)

lemma prefixes_zero (b : B 0) : prefixes b 0 = {1} := rfl
lemma prefixes_succ (b : B 0) (n : ℕ) :
    prefixes b (n+1) = prefixes b n ∪ (fun x => x * (α^n) (j 0 b)) '' prefixes b n := rfl

lemma pref_fin (b : B 0) (n : ℕ) : (prefixes b n).Finite := by
  induction n with
  | zero => exact Set.finite_singleton 1
  | succ n ih => rw [prefixes_succ]; exact ih.union (ih.image _)

lemma pref_range (b : B 0) (n : ℕ) : ∀ x ∈ prefixes b (n+1), x ∈ (j n).range := by
  induction n with
  | zero =>
    intro x hx
    simp [prefixes_succ,prefixes_zero] at hx
    rcases hx with rfl | rfl
    · exact ⟨b,rfl⟩
    · exact (j 0).range.one_mem
  | succ n ih =>
    intro x hx
    rw [prefixes_succ] at hx
    rcases hx with hh | ⟨y,hy,rfl⟩
    · exact j_mono (Nat.le_succ n) (ih _ hh)
    · exact (j (n+1)).range.mul_mem (j_mono (Nat.le_succ n) (ih _ hy)) (orbit_mem _ _)

lemma pref_card {b : B 0} (hb : ∀ n : ℕ, (α^(n+1)) (j 0 b) ∉ (j n).range) (n : ℕ) :
    (prefixes b n).ncard = 2^n := by
  induction n with
  | zero => simp [prefixes_zero]
  | succ n ih =>
    let f := fun x => x * (α^n) (j 0 b)
    have hd : Disjoint (prefixes b n) (f '' prefixes b n) := by
      rw [Set.disjoint_left]
      rintro x hx ⟨y,hy,rfl⟩
      cases n with
      | zero =>
        change y = 1 at hy
        change f y = 1 at hx
        exact escape_nontrivial hb (by simpa [f,hy] using hx)
      | succ n =>
        have hh := pref_range b n _ hx
        exact hb n (((j n).range.mul_mem_cancel_left (pref_range b n _ hy)).mp hh)
    have hi : Function.Injective f := fun _ _ he => mul_right_cancel he
    rw [prefixes_succ, Set.ncard_union_eq hd (pref_fin b n) ((pref_fin b n).image f),
      Set.ncard_image_of_injective _ hi, ih, pow_succ, mul_two]

end Stage
end
end EW
