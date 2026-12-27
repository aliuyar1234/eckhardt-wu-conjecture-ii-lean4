module

public import EW.NoGrowth

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
open scoped Pointwise

variable {G : Type} [Group G]

lemma word_bound {T : Set G} (hT : Subgroup.closure T = ⊤)
    {S : Set G} (hS : S.Finite) : ∃ m : ℕ, S ⊆ (insert 1 (T ∪ T⁻¹))^m := by
  let U := insert 1 (T ∪ T⁻¹)
  have he (x : G) : ∃ n : ℕ, x ∈ U ^ n ∧ x⁻¹ ∈ U ^ n := by
    have hx : x ∈ Subgroup.closure T := by rw [hT]; exact Subgroup.mem_top _
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      refine ⟨1,?_⟩
      rw [pow_one]
      exact ⟨.inr (.inl hx),.inr (.inr (Set.mem_inv.mpr (by rwa [inv_inv])))⟩
    | one => exact ⟨0,by simp⟩
    | mul x y _ _ ih ih' =>
      obtain ⟨i,hi,hi'⟩ := ih
      obtain ⟨j,hj,hj'⟩ := ih'
      exact ⟨i+j,by rw [pow_add]; exact Set.mul_mem_mul hi hj,
        by rw [mul_inv_rev,add_comm,pow_add]; exact Set.mul_mem_mul hj' hi'⟩
    | inv x _ ih => obtain ⟨i,hi,hi'⟩ := ih; exact ⟨i,hi',by rwa [inv_inv]⟩
  choose n hn using he
  obtain ⟨m,hm⟩ := (hS.image n).bddAbove
  exact ⟨m,fun x hx => Set.pow_subset_pow_right (s := U) (.inl rfl) (hm ⟨x,hx,rfl⟩) (hn x).1⟩

theorem Stage.all_balls (T : Set Stage.G) (ht : T.Finite) (hg : Subgroup.closure T = ⊤)
    (C d : ℕ) : ∃ n : ℕ, C * (n+1)^d < ((insert 1 (T ∪ T⁻¹))^n).ncard := by
  obtain ⟨m,hm⟩ := word_bound hg Stage.S_fin
  obtain ⟨n,hn⟩ := Stage.no_polynomial (C*(m+1)^d) d
  refine ⟨m*n,lt_of_le_of_lt ?_ (hn.trans_le (Set.ncard_le_ncard ?_
    (finite_powers ((ht.union ht.inv).insert 1) _)))⟩
  · rw [mul_assoc,← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) _)
  · rw [pow_mul]
    exact Set.pow_subset_pow_left hm

end EW
