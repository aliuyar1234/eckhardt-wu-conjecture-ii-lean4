module

public import EW.Atoms

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section

variable {X Y I : Type} [CommGroup X] [CommGroup Y]

namespace Signs

def chooseFlip (a : X) (z : ℤˣ) := if z = 1 then 1 else a

lemma choose_mul {a : X} (ha : a*a=1) (u v : ℤˣ) :
    chooseFlip a (u*v) = chooseFlip a u * chooseFlip a v := by
  rcases Int.units_eq_one_or u with rfl|rfl <;> rcases Int.units_eq_one_or v with rfl|rfl <;>
    simp [chooseFlip,show (-1:ℤˣ) ≠ 1 by decide,ha]

variable (d : Signs X)

def shear (u v : X) {a : X} (ha : a*a=1) : X →* X where
  toFun x := chooseFlip a (d.χ u x * d.χ v x) * x
  map_one' := by simp [d.one,chooseFlip]
  map_mul' x y := by
    rw [d.mul,d.mul,mul_mul_mul_comm (d.χ u x),choose_mul ha,mul_mul_mul_comm]

variable {u v a : X} (ha : a*a=1) (hu : d.χ u a = -1) (hv : d.χ v a = -1)

lemma flip_value (h : d.χ v a = -1) (z : ℤˣ) : d.χ v (chooseFlip a z) = z := by
  rcases Int.units_eq_one_or z with rfl|rfl <;>
    simp [chooseFlip,d.one,h,show (-1:ℤˣ) ≠ 1 by decide]

include hv in
lemma shear_value (u : X) (x : X) : d.χ v (d.shear u v ha x) = d.χ u x := by
  change d.χ v (chooseFlip a _ * x) = _
  rw [d.mul,d.flip_value hv,mul_assoc,Int.units_mul_self,mul_one]

include hu hv in
lemma shear_inv : Function.Involutive (d.shear u v ha) := by
  intro x
  have hh : d.χ u (d.shear u v ha x) = d.χ v x := by
    change d.χ u (chooseFlip a _ * x) = _
    rw [d.mul,d.flip_value hu,mul_comm (d.χ u x),mul_assoc,Int.units_mul_self,mul_one]
  change chooseFlip a (d.χ u (d.shear u v ha x) * d.χ v (d.shear u v ha x)) *
    (chooseFlip a (d.χ u x * d.χ v x) * x) = x
  rw [hh,d.shear_value ha hv,mul_comm (d.χ v x),← mul_assoc,← choose_mul ha,Int.units_mul_self,
    chooseFlip,ite_eq_left rfl,one_mul]

variable [Fintype X] {N : Type} [Group N] {A : Type*} [CStarAlgebra A]

lemma atom_transport (f : X →* A) (β : Aut A) (e : Equiv.Perm X)
    (he : ∀ x, β (f x) = f (e x)) (hs : ∀ x, d.χ v (e x) = d.χ u x) :
    β (d.atom f u) = d.atom f v := by
  rw [atom,action_avg,atom]
  apply avg_eq e
  intro x
  rw [map_smul,he,hs]

include ha hu hv in
lemma match_atom (s : System N A) (hr : Rich N) {f : X →* N} (hf : Function.Injective f) :
    ∃ g : N, Ad (s.unit g) (d.atom (s.u.comp f) u) = d.atom (s.u.comp f) v := by
  have hi := d.shear_inv ha hu hv
  obtain ⟨g,hg⟩ := hr.hom X f (f.comp (d.shear u v ha)) hf (hf.comp hi.injective)
  let e := Equiv.ofBijective _ hi.bijective
  refine ⟨g,d.atom_transport _ _ e ?_ (d.shear_value ha hv _)⟩
  intro x
  rw [MonoidHom.comp_apply,ad_group s.unit,hg,mul_inv_cancel_right]
  rfl
end Signs
end
end EW
