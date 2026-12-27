module

public import EW.Signs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section

variable {X Y I : Type} [CommGroup X] [CommGroup Y]

variable {A : Type*} [CStarAlgebra A] [Fintype X]

namespace Signs
variable (d : Signs X) (f : X →* A)

def atom (a : X) : A := avg (fun g => signC (d.χ a g) • f g)

lemma atom_mem {D : StarSubalgebra ℂ A} (h : ∀ g, f g ∈ D) (a : X) : d.atom f a ∈ D :=
  avg_in (fun i => D.smul_mem (h i) _)

lemma atom_comm {x : A} (h : ∀ g, Commute x (f g)) (a : X) : Commute x (d.atom f a) :=
  (Commute.sum_right _ _ _ (fun g _ => (h g).smul_right (signC (d.χ a g)))).smul_right _

lemma eigen (a g : X) : f g * d.atom f a = signC (d.χ a g) • d.atom f a := by
  have he (v : ℂ) (h : X → A) : v • avg h = avg (fun t => v • h t) := by
    rw [avg,avg,smul_comm v,Finset.smul_sum]
  rw [atom,mul_avg,he]
  apply avg_eq (Equiv.mulLeft g)
  intro x
  change _ = _ • signC (d.χ a (g*x)) • f (g*x)
  rw [mul_smul_comm,← map_mul f,smul_smul,← map_mul signC,d.mul,← mul_assoc,Int.units_mul_self,one_mul]

lemma eigen' (a g : X) : d.atom f a * f g = signC (d.χ a g) • d.atom f a :=
  ((d.atom_comm f (x := f g) (fun x => by
    rw [commute_iff_eq,← map_mul f,← map_mul f,mul_comm]) a).symm.eq).trans (d.eigen f a g)

lemma atom_left {x : A} (a : X) (h : ∀ g, f g*x = signC (d.χ a g) • x) :
    d.atom f a * x = x := by
  rw [atom,avg_mul]
  calc
    _ = avg (fun _ : X => x) := by
      congr 1
      funext g
      rw [smul_mul_assoc,h,smul_smul,← map_mul signC,Int.units_mul_self,map_one,one_smul]
    _ = _ := avg_const _

lemma atom_star (hf : ∀ g, f g ∈ unitary A) (a : X) : star (d.atom f a) = d.atom f a := by
  rw [atom,star_avg]
  apply avg_eq (Equiv.inv X)
  intro g
  change _ = signC (d.χ a g⁻¹) • f g⁻¹
  rw [star_smul,signC_star,d.inv,unit_inv hf]

lemma atom_proj (hf : ∀ g, f g ∈ unitary A) (a : X) : IsStarProjection (d.atom f a) :=
  ⟨d.atom_left f _ (d.eigen f a),d.atom_star f hf a⟩

lemma atom_zero {x : A} (a : X) {b : X} (h : a ≠ b)
    (hx : ∀ g, f g*x = signC (d.χ b g) • x) : d.atom f a * x = 0 := by
  obtain ⟨g,hg⟩ := not_forall.mp (mt (d.separates a b) h)
  have he := mul_assoc (d.atom f a) (f g) x
  rw [eigen',hx,smul_mul_assoc,mul_smul_comm] at he
  exact (smul_eq_zero.mp (show (signC (d.χ a g)-signC (d.χ b g)) • (d.atom f a*x) = 0
    by rw [sub_smul,he,sub_self])).resolve_left (sub_ne_zero.mpr (signC_sep hg))

lemma atom_orth (hf : ∀ g, f g ∈ unitary A) : Orth (d.atom f) :=
  ⟨d.atom_proj f hf,fun i j he => d.atom_zero f i he (d.eigen f j)⟩

lemma cancel_sign {g : X} (hg : g ≠ 1) : ∑ a, signC (d.χ a g) = 0 := by
  obtain ⟨x,hx⟩ := d.minus hg
  have h := Equiv.sum_comp (Equiv.mulLeft x) (fun a => signC (d.χ a g))
  have he (a : X) : signC (d.χ (Equiv.mulLeft x a) g) = -signC (d.χ a g) := by
    change signC (d.χ (x*a) g) = _
    rw [d.left_mul,d.symm x,hx,map_mul,signC_neg,neg_one_mul]
  simp only [he,Finset.sum_neg_distrib] at h
  linear_combination -h / 2

lemma atom_sum : ∑ a, d.atom f a = 1 := by
  classical
  unfold atom avg
  rw [← Finset.smul_sum,Finset.sum_comm,Fintype.sum_eq_single (1:X)]
  · simp only [d.one,map_one,one_smul,Finset.sum_const,Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℂ]
    rw [inv_smul_smul₀]
    exact_mod_cast Fintype.card_pos.ne'
  · intro x hx
    rw [← Finset.sum_smul,d.cancel_sign hx,zero_smul]

end Signs
end
end EW
