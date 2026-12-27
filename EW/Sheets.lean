module

public import EW.Triples
public import Mathlib.GroupTheory.Perm.Fin

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
open Equiv Equiv.Perm Subgroup

abbrev J := Fin 4
abbrev Next (L : Type) [Fintype L] [DecidableEq L] := alternatingGroup (J × L)

variable {X : Type} [Fintype X] [DecidableEq X]

lemma altTop (M : Subgroup (alternatingGroup X))
    (h : alternatingGroup X ≤ M.map (alternatingGroup X).subtype) : M = ⊤ := by
  apply eq_top_iff.mpr
  intro a _
  obtain ⟨b, hb, hba⟩ := h a.property
  exact (show b = a from Subtype.ext hba) ▸ hb

lemma genCycle (o a d : X) (hoa : o ≠ a) (hod : o ≠ d) (had : a ≠ d)
    (b : Perm X) (hb : b ∈ alternatingGroup X) (ho : b o = o)
    (hc : ∀ x, x ≠ o → b.SameCycle a x) :
    ∀ M : Subgroup (alternatingGroup X), (⟨b,hb⟩ : alternatingGroup X) ∈ M →
    (⟨tri o a d,tri_mem_alt hoa had⟩ : alternatingGroup X) ∈ M → M = ⊤ := by
  intro M hm hn
  let S := M.map (alternatingGroup X).subtype
  have hb' : b ∈ S := ⟨_, hm, rfl⟩
  have hp : tri o a d ∈ S := ⟨_, hn, rfl⟩
  have he (x : X) : Link S o x := by
    by_cases h : x = o
    · exact Or.inl h.symm
    obtain ⟨n, hn⟩ := hc x h
    have hh := (Link.of_tri hoa hod had hp).act (b ^ n) (fun u hu =>
      S.mul_mem (S.mul_mem (S.zpow_mem hb' n) hu) (S.inv_mem (S.zpow_mem hb' n)))
    rwa [zpow_apply_eq_self_of_apply_eq_self ho n, hn] at hh
  exact altTop M (Link.alt_le fun x y => (he x).symm.trans (he y))

variable {L : Type} [Fintype L] [DecidableEq L]

def index (e : L ≃ Fin (Fintype.card L)) : (J × L) ≃ Fin (4 * Fintype.card L) :=
  (prodCongr (Equiv.refl J) e).trans finProdFinEquiv

omit [DecidableEq L] in
lemma index_val (e : L ≃ Fin (Fintype.card L)) (j : J) (x : L) :
    (index e (j,x)).val = (e x).val + Fintype.card L * j.val := rfl

lemma cycle_except_last (n : ℕ) (hn : 3 ≤ n) (x : Fin n) (hx : x.val ≠ n-1) :
    Fin.cycleRange (⟨n-2, by omega⟩ : Fin n) x ≠ x := by
  let i : Fin n := ⟨n-2, by omega⟩
  have hl : x ≤ i := by simp [i, Fin.le_def]; omega
  intro he
  have h := Fin.coe_cycleRange_of_le hl
  change i.cycleRange x = x at he
  rw [he] at h
  split at h
  · rename_i hxi
    have hv := congrArg Fin.val hxi
    change x.val = n-2 at hv
    omega
  · omega

def GoodPair (b c : Next L) : Prop :=
  (∀ M : Subgroup (Next L), b ∈ M → c ∈ M → M = ⊤) ∧
  (∀ j : J, ∃ x : L, (b.val (j,x)).1 = j ∧ (c.val (j,x)).1 = j) ∧
  (∃ x : J × L, (b.val x).1 ≠ x.1 ∧ (c.val x).1 = x.1) ∧
  (∃ x : J × L, (c.val x).1 ≠ x.1)

theorem goodPair_exists (hL : 16 ≤ Fintype.card L) : ∃ b c : Next L, GoodPair b c := by
  let m := Fintype.card L
  have hm : 16 ≤ m := hL
  let e : L ≃ Fin m := Fintype.equivFin _
  let f := index e
  let i : Fin (4*m) := ⟨4*m-2, by omega⟩
  let b := f.symm.permCongr i.cycleRange
  let l (x : Fin m) := e.symm x
  let o : J × L := (3,l ⟨m-1, by omega⟩)
  let a : J × L := (0,l ⟨0, by omega⟩)
  let d : J × L := (0,l ⟨1, by omega⟩)
  have ofval : (f o).val = 4*m-1 := by
    simp [f, o, index_val, l, m]
    omega
  have hoa : o ≠ a := by simp [o, a]
  have hod : o ≠ d := by simp [o, d]
  have had : a ≠ d := by simp [a, d, l, Fin.ext_iff]
  have hb : b ∈ alternatingGroup (J × L) := by
    rw [mem_alternatingGroup, sign_permCongr, Fin.sign_cycleRange]
    have hi : i.val = 2 * (2*m-1) := by dsimp [i]; omega
    rw [hi, pow_mul, Int.units_sq, one_pow]
  have bo : b o = o := by
    have h : i < f o := by simp only [Fin.lt_def, ofval, i]; omega
    simp [b, permCongr_apply, Fin.cycleRange_of_gt h]
  have same (x : J × L) (hx : x ≠ o) : b.SameCycle a x := by
    have : NeZero (4*m) := ⟨by omega⟩
    have hc := Fin.isCycle_cycleRange (i := i) (by simp [i, Fin.ext_iff]; omega)
    have hne (y : J × L) (hy : y ≠ o) : i.cycleRange (f y) ≠ f y := by
      exact cycle_except_last _ (by omega) _ fun he =>
        hy (f.injective (Fin.ext (he.trans ofval.symm)))
    obtain ⟨z, hz⟩ := hc.sameCycle (hne a hoa.symm) (hne x hx)
    refine ⟨z, ?_⟩
    change (f.symm.permCongrHom i.cycleRange ^ z) a = x
    rw [← map_zpow]
    change f.symm.permCongr _ a = x
    simp [permCongr_apply, hz]
  have step (j : J) (x y : Fin m) (hxy : (y : ℕ) = x.val+1)
      (hx : x.val + 2 < m) : b (j,l x) = (j,l y) := by
    have hi : f (j,l x) < i := by
      rw [Fin.lt_def, index_val]
      simp only [l, e.apply_symm_apply, i]
      fin_cases j <;> simp [m] at * <;> omega
    dsimp only [b]
    rw [permCongr_apply, symm_symm, symm_apply_eq]
    apply Fin.ext
    rw [Fin.coe_cycleRange_of_lt hi, index_val, index_val]
    simp [l, hxy, add_right_comm]
  refine ⟨⟨b, hb⟩, ⟨tri o a d, tri_mem_alt hoa had⟩, genCycle o a d hoa hod had b hb bo same, ?_, ?_, ?_⟩
  · intro j
    let x : Fin m := ⟨2, by omega⟩
    let y : Fin m := ⟨3, by omega⟩
    have hx : (j,l x) ≠ o := by simp [o, l, x, Fin.ext_iff]; omega
    have ha : (j,l x) ≠ a := by
      intro h; have hs := e.symm.injective (congrArg Prod.snd h : l x = l ⟨0, by omega⟩)
      exact absurd (congrArg Fin.val hs) (by change ¬ (2:ℕ) = 0; decide)
    have hd : (j,l x) ≠ d := by
      intro h; have hs := e.symm.injective (congrArg Prod.snd h : l x = l ⟨1, by omega⟩)
      exact absurd (congrArg Fin.val hs) (by change ¬ (2:ℕ) = 1; decide)
    exact ⟨l x, congrArg Prod.fst (step j x y rfl (by dsimp [x]; omega)),
      congrArg Prod.fst (tri_fix hx ha hd)⟩
  · let z : J × L := (0,l ⟨m-1, by omega⟩)
    have hi : f z < i := by
      simp [Fin.lt_def, z, f, index_val, l, i, m]
      omega
    have bz : b z = (1,l ⟨0, by omega⟩) := by
      dsimp only [b]
      rw [permCongr_apply, symm_symm, symm_apply_eq]
      apply Fin.ext
      rw [Fin.coe_cycleRange_of_lt hi]
      simp [f, z, index_val, l, m]
      omega
    have ha : z ≠ a := by simp [z, a, l, Fin.ext_iff]; omega
    have hd : z ≠ d := by simp [z, d, l, Fin.ext_iff]; omega
    exact ⟨z, by change (b z).1 ≠ z.1; rw [bz]; change (1:J) ≠ 0; decide,
      congrArg Prod.fst (tri_fix (by simp [z, o]) ha hd)⟩
  · exact ⟨o, by change (tri o a d o).1 ≠ o.1; rw [tri_fst hoa hod]; change (0:J) ≠ 3; decide⟩

end EW
