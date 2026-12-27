module

public import EW.Group

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section

open SemidirectProduct Multiplicative
variable {N : Type} [Group N] (α : MulAut N) {K : Subgroup N} {n : ℕ}

def block (α : MulAut N) (n : ℕ) (K : Subgroup N) (i : Fin (n+1) × K) : Total α :=
  generator α ^ i.1.val * inl i.2.val

lemma block_degree (i : Fin (n+1) × K) : (rightHom (block α n K i)).toAdd = i.1.val := by
  rw [block,map_mul,map_pow]
  change ((ofAdd (1:ℤ)) ^ i.1.val * 1).toAdd = _
  rw [mul_one,← zpow_natCast,← ofAdd_zsmul]
  simp

lemma block_injective (n : ℕ) (K : Subgroup N) : Function.Injective (block α n K) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ he
  have hh := congrArg (fun z : Total α => (rightHom z).toAdd) he
  simp only [block_degree, Nat.cast_inj] at hh
  have h : i = j := Fin.ext hh
  subst j
  exact Prod.ext rfl (Subtype.ext (inl_injective (mul_left_cancel he)))

lemma block_move {b : N} (h : ∀ i : Fin (n+1), (α^(i.val+1)).symm b ∈ K)
    (x : Fin (n+1) × K) :
    inl b * generator α * block α n K x ∈ Set.range (block α n K) ↔ x.1.val < n := by
  constructor
  · rintro ⟨i,hi⟩
    have hh := congrArg (fun z : Total α => (rightHom z).toAdd) hi
    rw [block_degree,map_mul rightHom,map_mul rightHom] at hh
    change (i.1.val : ℤ) = (1 * ofAdd (1:ℤ) * rightHom (block α n K x)).toAdd at hh
    rw [one_mul,toAdd_mul,block_degree,toAdd_ofAdd] at hh
    omega
  · intro hx
    let u : K := ⟨_,h x.1⟩
    refine ⟨(⟨x.1.val+1,by omega⟩,u*x.2),?_⟩
    change generator α ^ (x.1.val+1) * inl ((α^(x.1.val+1)).symm b * x.2.val) =
      _ * _ * (generator α ^ x.1.val * inl x.2.val)
    rw [map_mul,← mul_assoc, generator_acts,MulEquiv.apply_symm_apply,pow_succ']
    simp only [mul_assoc]

namespace Stage

theorem folner (n : ℕ) : ∃ (K : Subgroup H) (_ : Finite K),
    ∀ g ∈ S, ∀ i, g * block Stage.α n K i ∈ Set.range (block Stage.α n K) ↔ i.1.val < n := by
  let f (z : Fin (n+1) × B 0) := (Stage.α^(z.1.val+1)).symm (j 0 z.2)
  let K := Subgroup.closure (Set.range f)
  refine ⟨K,locallyFinite _ (Set.finite_range f),?_⟩
  rintro g (hg|⟨b,rfl⟩) i
  · have hh : g = inl 1 * generator Stage.α := by rw [map_one,one_mul]; exact hg
    rw [hh]
    exact block_move Stage.α (fun i => by rw [map_one]; exact K.one_mem) i
  · exact block_move Stage.α (K := K) (b := j 0 b) (fun i => Subgroup.subset_closure ⟨(i,b),rfl⟩) i

end Stage
end
end EW
