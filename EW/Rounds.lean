module

public import EW.Closing

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section
open Finset

variable {A : Type*} [CStarAlgebra A] {m n i j : ℕ}

lemma block_lt (hj : j < n) (hi : i < m) : j*m+i < n*m :=
  (Nat.add_lt_add_left hi (j*m)).trans_le (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right m hj)

lemma block_unique {a b : ℕ} (hi : i < m) (hj : j < m) (h : a*m+i = b*m+j) : i = j := by
  have hh := congrArg (· % m) h
  rwa [Nat.mul_add_mod_self_right,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hi,
    Nat.mod_eq_of_lt hj] at hh

lemma rotate_mod (i : Fin m) : (finRotate m i).val = (i.val+1) % m := by
  rcases rotate_cases i with h|⟨h,hh⟩
  · have := (finRotate m i).isLt
    rw [h] at this
    rw [h,Nat.mod_eq_of_lt this]
  · rw [h,hh,Nat.mod_self]

def groupLevels (e : ℕ → A) (m n i : ℕ) := ∑ j : Fin n, e (j.val*m+i)

lemma group_range (e : ℕ → A) (m n i : ℕ) :
    groupLevels e m n i = ∑ j ∈ range n, e (j*m+i) :=
  Fin.sum_univ_eq_sum_range (fun j => e (j*m+i)) n

lemma group_sum (e : ℕ → A) (m n : ℕ) :
    ∑ i ∈ range m, groupLevels e m n i = ∑ a ∈ range (n*m), e a := by
  induction n with
  | zero => simp [groupLevels]
  | succ n ih =>
    simp only [group_range] at ih ⊢
    rw [Nat.succ_mul,sum_range_add,← ih]
    simp only [sum_range_succ,sum_add_distrib]

lemma group_stride (e : ℕ → A) (hm : 0 < m) (n : ℕ) :
    groupLevels e m n 0 = ∑ i ∈ Marker.stride m n, e i := by
  rw [group_range,Marker.stride,sum_image]
  · simp only [add_zero]
  · exact fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_right hm he

structure Round (γ : Aut A) (m : ℕ) (e : ℕ → A) : Prop where
  orth : Orth (fun i : Fin m => e i.val)
  step : ∀ i < m, γ (e i) = e ((i+1)%m)

namespace Round

variable {γ : Aut A} {e : ℕ → A}

lemma proj (h : Round γ m e) {i : ℕ} (hi : i < m) : IsStarProjection (e i) :=
  h.orth.proj ⟨i,hi⟩

lemma zero (h : Round γ m e) {i j : ℕ} (hi : i < m) (hj : j < m) (hij : i ≠ j) :
    e i * e j = 0 := h.orth.zero ⟨i,hi⟩ ⟨j,hj⟩ (fun he => hij (congrArg Fin.val he))

lemma iterate (h : Round γ m e) {i : ℕ} (hi : i < m) : (γ^i) (e 0) = e i := by
  induction i with
  | zero => rw [pow_zero]; rfl
  | succ i ih => rw [pow_succ_act,ih (by omega),h.step _ (by omega),Nat.mod_eq_of_lt hi]

lemma last (h : Round γ m e) (hm : 0 < m) : (γ^m) (e 0) = e 0 := by
  obtain _|m := m
  · omega
  rw [pow_succ_act,h.iterate (by omega),h.step m (by omega),Nat.mod_self]

lemma on_fin (h : Round γ m e) (i : Fin m) : γ (e i.val) = e (finRotate m i).val := by
  rw [h.step _ i.isLt,rotate_mod]

lemma sum_fixed (h : Round γ m e) : γ (∑ i ∈ range m, e i) = ∑ i ∈ range m, e i := by
  rw [← Fin.sum_univ_eq_sum_range,map_sum]
  exact Fintype.sum_equiv (finRotate m) _ _ h.on_fin

lemma rows (h : Round γ (n*m) e) (hi : i < m) :
    Orth (fun j : Fin n => e (j.val*m+i)) := by
  let f (j : Fin n) : Fin (n*m) := ⟨j.val*m+i,block_lt j.isLt hi⟩
  apply h.orth.reindex (f := f)
  intro x y he
  have hh : x.val*m+i = y.val*m+i := congrArg (@Fin.val (n*m)) he
  exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_right_cancel hh))

lemma group (h : Round γ (n*m) e) : Round γ m (groupLevels e m n) := by
  constructor
  · refine ⟨fun i => (h.rows i.isLt).sum_proj _,fun i j he => ?_⟩
    rw [groupLevels,groupLevels,sum_mul_sum]
    exact sum_eq_zero fun a _ => sum_eq_zero fun b _ =>
      h.zero (block_lt a.isLt i.isLt) (block_lt b.isLt j.isLt)
        (fun hh => he (Fin.ext (block_unique i.isLt j.isLt hh)))
  · intro i hi
    rw [groupLevels,map_sum,groupLevels]
    by_cases hh : i+1 = m
    · apply Fintype.sum_equiv (finRotate n)
      intro a
      rw [h.step _ (block_lt a.isLt hi),rotate_mod,add_assoc,hh,Nat.mod_self,add_zero,
        ← Nat.succ_mul,Nat.mul_mod_mul_right]
    · have h' : i+1 < m := by omega
      apply sum_congr rfl
      intro a _
      rw [h.step _ (block_lt a.isLt hi),add_assoc,Nat.mod_eq_of_lt (block_lt a.isLt h'),
        Nat.mod_eq_of_lt h']

end Round
end
end EW
