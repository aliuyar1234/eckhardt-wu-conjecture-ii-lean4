module

public import EW.Events

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW.Marker
noncomputable section
open scoped Classical
open Function Finset

variable {A : Type} [One A] [Fintype A] {n l L i j : ℕ}

variable [DecidableEq A]

lemma first_bound (A : Type) [One A] [Fintype A] [DecidableEq A]
    (hl : 0 < l) (hn : l+L ≤ n) (h2 : 2*l ≤ n)
    (hm : 4*l*(l+1) ≤ Fintype.card A) (hL : 2*Fintype.card A*(l+1) ≤ L) :
    Fintype.card (Words A n) ≤ (l+1)*(event A n l L 0).card := by
  let t := levels A n l L (range l)
  have he : t.card = l*(event A n l L 0).card := by
    rw [show t = _ from rfl,levels_card A hn (fun i hi => mem_range.mp hi),card_range]
  have hw : tᶜ.card ≤ (marked A n (2*l)).card + (marked A n L)ᶜ.card :=
    (card_le_card (missed hl)).trans (card_union_le _ _)
  have hh : (l+1)*tᶜ.card ≤ Fintype.card (Words A n) :=
    (Nat.mul_le_mul_left _ hw).trans (bound_bad hm Fintype.card_pos hL (count_marked A h2)
      (count_unmarked A (show L ≤ n by omega)))
  have ht := card_add_card_compl t
  have h' : tᶜ.card ≤ (event A n l L 0).card := by
    exact Nat.le_of_mul_le_mul_left (by nlinarith) hl
  nlinarith

def stride (a b : ℕ) := (range b).image (fun i => i*a)

lemma stride_card {a : ℕ} (ha : 0 < a) (b : ℕ) : (stride a b).card = b := by
  rw [stride,card_image_of_injective _ (fun x y he => Nat.eq_of_mul_eq_mul_right ha he),card_range]

lemma stride_lt {a b : ℕ} (ha : 0 < a) (i : ℕ) (hi : i ∈ stride a b) :
    i < b*a := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact Nat.mul_lt_mul_of_pos_right (mem_range.mp hj) ha

def remainder (A : Type) [One A] [Fintype A] [DecidableEq A] (n l L M : ℕ) :=
  (levels A n l L (range M))ᶜ

def reserve (A : Type) [One A] [Fintype A] [DecidableEq A] (n l L a b : ℕ) :=
  levels A n l L (stride a b)

lemma comparison (A : Type) [One A] [Fintype A] [DecidableEq A]
    {a b r c : ℕ} (ha : 0 < a) (hb : c*(r+2) ≤ b)
    (hl : l = b*a + r + 1) (hn : l+L ≤ n) (h2 : 2*l ≤ n)
    (hm : 4*l*(l+1) ≤ Fintype.card A) (hL : 2*Fintype.card A*(l+1) ≤ L) :
    c * (remainder A n l L (b*a)).card ≤ (reserve A n l L a b).card := by
  have he := first_bound A (by omega : 0 < l) hn h2 hm hL
  have hr (i : ℕ) (hi : i ∈ range (b*a)) : i < l := (mem_range.mp hi).trans (by omega)
  have hs (i : ℕ) (hi : i ∈ stride a b) : i < l := (stride_lt ha _ hi).trans (by omega)
  rw [remainder,reserve,card_compl,levels_card A hn hr,card_range,levels_card A hn hs,stride_card ha]
  calc
    _ ≤ c * ((r+2) * (event A n l L 0).card) := by
      apply Nat.mul_le_mul_left
      apply Nat.sub_le_iff_le_add.mpr
      exact he.trans (by rw [← add_mul,show r+2+b*a=l+1 by omega])
    _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hb

end
end EW.Marker
