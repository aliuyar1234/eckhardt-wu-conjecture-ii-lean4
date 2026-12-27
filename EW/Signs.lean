module

public import EW.Counting

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section

variable {X Y I : Type} [CommGroup X] [CommGroup Y]

structure Signs (X : Type) [CommGroup X] where
  χ : X → X → ℤˣ
  mul : ∀ a x y, χ a (x*y) = χ a x * χ a y
  symm : ∀ a x, χ a x = χ x a
  separates : ∀ a b, (∀ x, χ a x = χ b x) → a = b

namespace Signs
variable (d : Signs X)

lemma one (a : X) : d.χ a 1 = 1 :=
  mul_left_cancel ((d.mul a 1 1).symm.trans (by simp))

lemma left_one (a : X) : d.χ 1 a = 1 := by rw [d.symm,d.one]

lemma left_mul (a b x : X) : d.χ (a*b) x = d.χ a x * d.χ b x := by
  rw [d.symm,d.mul,d.symm x a,d.symm x b]

lemma inv (a x : X) : d.χ a x⁻¹ = d.χ a x := by
  apply mul_left_cancel (a := d.χ a x)
  rw [← d.mul,mul_inv_cancel,d.one,Int.units_mul_self]

lemma minus {a : X} (h : a ≠ 1) : ∃ x, d.χ a x = -1 := by
  by_contra! h'
  exact h (d.separates _ _ fun x => ((Int.units_eq_one_or _).resolve_right (h' x)).trans
    (d.left_one x).symm)

def product (e : Signs Y) : Signs (X × Y) where
  χ a x := d.χ a.1 x.1 * e.χ a.2 x.2
  mul a x y := by
    simp only [Prod.fst_mul,Prod.snd_mul,d.mul,e.mul,mul_mul_mul_comm]
  symm a x := by rw [d.symm,e.symm]
  separates a b h := Prod.ext (d.separates _ _ fun x => by
    simpa only [e.one,mul_one] using h (x,1)) (e.separates _ _ fun y => by
    simpa only [d.one,one_mul] using h (1,y))

lemma eval_single [Fintype I] [DecidableEq I] (x : I → X) (i : I) (a : X) :
    (∏ j, d.χ (x j) ((Pi.mulSingle i a : I → X) j)) = d.χ (x i) a := by
  rw [Fintype.prod_eq_single i,Pi.mulSingle_eq_same]
  exact fun j h => by rw [Pi.mulSingle_eq_of_ne h,d.one]

def pi (I : Type) [Fintype I] : Signs (I → X) where
  χ a x := ∏ i, d.χ (a i) (x i)
  mul a x y := by simp only [Pi.mul_apply,d.mul,Finset.prod_mul_distrib]
  symm a x := Finset.prod_congr rfl fun _ _ => d.symm _ _
  separates a b h := by
    classical
    funext i
    exact d.separates _ _ fun x =>
      (d.eval_single a i x).symm.trans ((h _).trans (d.eval_single b i x))

lemma pi_single [Fintype I] [DecidableEq I] (x : I → X) (i : I) (a : X) :
    (d.pi I).χ x (Pi.mulSingle i a) = d.χ (x i) a := d.eval_single x i a

def bit : Signs ℤˣ where
  χ a x := if a = 1 then 1 else x
  mul a x y := by split <;> simp
  symm a x := by
    rcases Int.units_eq_one_or a with rfl|rfl <;> rcases Int.units_eq_one_or x with rfl|rfl <;> decide
  separates a b h := by
    have e := h (-1)
    rcases Int.units_eq_one_or a with rfl|rfl <;> rcases Int.units_eq_one_or b with rfl|rfl <;>
      first | rfl | exact absurd e (by decide)

lemma bit_flip (a : ℤˣ) : bit.χ a (-1) = a := by
  rcases Int.units_eq_one_or a with rfl|rfl <;> decide

lemma bit_single [Fintype I] [DecidableEq I] (x : I → ℤˣ) (i : I) :
    (bit.pi I).χ x (Pi.mulSingle i (-1)) = x i := by rw [pi_single,bit_flip]

end Signs

abbrev Bits (I : Type) := I → ℤˣ
abbrev Alphabet (n : ℕ) := Bits (Fin n)

lemma alpha_card (n : ℕ) : Fintype.card (Alphabet n) = 2^n := by
  rw [Fintype.card_fun,Fintype.card_units_int,Fintype.card_fin]

def signC : ℤˣ →* ℂ where
  toFun x := ((x.val : ℤ) : ℂ)
  map_one' := by simp
  map_mul' x y := by simp

lemma signC_neg : signC (-1) = -1 := by simp [signC]
lemma signC_star (a : ℤˣ) : star (signC a) = signC a := by
  rcases Int.units_eq_one_or a with rfl|rfl <;> simp [signC_neg]

lemma signC_unit (a : ℤˣ) : signC a ∈ unitary ℂ :=
  ⟨by rw [signC_star,← map_mul,Int.units_mul_self,map_one],
   by rw [signC_star,← map_mul,Int.units_mul_self,map_one]⟩

lemma signC_sep {a b : ℤˣ} (h : a ≠ b) : signC a ≠ signC b := by
  rcases Int.units_eq_one_or a with rfl|rfl <;> rcases Int.units_eq_one_or b with rfl|rfl <;>
    first | exact (h rfl).elim | norm_num [signC_neg]

end
end EW
