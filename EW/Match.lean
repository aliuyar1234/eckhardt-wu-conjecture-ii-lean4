module

public import EW.Frame

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section

variable {A : Type*} [CStarAlgebra A] {I J : Type} [Fintype I] {D : StarSubalgebra ℂ A}

lemma many_columns {p : I → A} {r : J × I → A} {q : A}
    (hp : Orth p) (hr : Orth r) (hin : ∀ i, p i ∈ D)
    (hq : ∀ a, q*r a = r a)
    (he : ∀ a : J × I, ∃ (u : A) (hu : u ∈ unitary A), u ∈ D ∧ Ad hu (p a.2) = r a) :
    ∃ v : J → A, Frame (∑ i, p i) v ∧ (∀ j, v j ∈ D) ∧ ∀ j, q*v j = v j := by
  classical
  choose u hu hD h using he
  let w (a : J × I) := u a * p a.2
  have hw (a : J × I) : Initial (p a.2) (w a) := contract_unit (hu a) (hp.proj _)
  have heq (a : J × I) : w a * star (w a) = r a :=
    (range_unit (hu a) (hp.proj a.2)).trans (h a)
  have hleft (a : J × I) : r a * w a = w a := by rw [← heq,(hw a).range_eq]
  have hq' (a : J × I) : q*w a = w a := (hw a).left_of_range (by rw [heq,hq])
  have ho (a b : J × I) (hn : a ≠ b) : star (w a) * w b = 0 :=
    col_orth (hr.proj _) (hr.zero a b hn) (hleft _) (hleft _)
  let v (j : J) := ∑ i, w (j,i)
  refine ⟨v,⟨hp.sum_proj _,?_,?_⟩,fun j => sum_mem fun i _ =>
    D.mul_mem (hD _) (hin _),fun j => by simp only [v,Finset.mul_sum,hq']⟩
  · intro j
    rw [show v j = _ from rfl,star_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum,Fintype.sum_eq_single i]
    · exact (hw (j,i)).init
    · exact fun k hk => ho _ _ (by simp [Ne.symm hk])
  · intro a b hab
    unfold v
    rw [star_sum,Finset.sum_mul_sum]
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => ho _ _ (by simp [hab])

namespace Signs
open scoped Finset
variable {X Y : Type} [CommGroup X] [CommGroup Y] [Fintype X] [Fintype Y]
    (d : Signs X) (e : Signs Y)

lemma product_atom (u : X →* A) (v : Y →* A) (f : X × Y →* A)
    (hf : ∀ x y, f (x,y) = u x * v y) (a : X) (b : Y) :
    (d.product e).atom f (a,b) = d.atom u a * e.atom v b := by
  rw [atom,atom,atom,avg,avg,avg,Fintype.card_prod,Fintype.sum_prod_type,smul_mul_assoc,
    mul_smul_comm,Finset.sum_mul_sum,smul_smul,Nat.cast_mul,mul_inv]
  simp only [product,hf,map_mul,smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm (signC (e.χ b _))]

def region (u : X →* A) (S : Finset X) : A := ∑ x ∈ S, d.atom u x

lemma region_proj (u : X →* A) (hu : ∀ g, u g ∈ unitary A) (S : Finset X) :
    IsStarProjection (d.region u S) := (d.atom_orth u hu).sum_proj _

lemma region_sub (u : X →* A) (hu : ∀ g, u g ∈ unitary A) {S : Finset X} {x : X} (hx : x ∈ S) :
    d.region u S * d.atom u x = d.atom u x := (d.atom_orth u hu).sum_mul hx

lemma region_mem (u : X →* A) (h : ∀ g, u g ∈ D) (S : Finset X) : d.region u S ∈ D :=
  sum_mem fun _ _ => d.atom_mem _ h _

lemma region_comm (u : X →* A) {x : A} (h : ∀ g, Commute x (u g)) (S : Finset X) :
    Commute x (d.region u S) := Commute.sum_right _ _ _ (fun _ _ => d.atom_comm _ h _)

lemma region_product (u : X →* A) (v : Y →* A) (f : X × Y →* A)
    (hf : ∀ x y, f (x,y) = u x * v y) (S : Finset X) (T : Finset Y) :
    (d.product e).region f (S ×ˢ T) = d.region u S * e.region v T := by
  rw [region,region,region,Finset.sum_product,Finset.sum_mul_sum]
  simp only [d.product_atom e u v f hf]

end Signs
end
end EW
