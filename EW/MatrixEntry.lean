module

public import EW.VectorTrace

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section

open scoped ComplexOrder CStarAlgebra InnerProductSpace Classical

variable {G : Type} [Group G]

variable {A : Type*} [CStarAlgebra A] {I : Type} [Fintype I]

lemma scalar_gram (z : I → ℂ) (b : I → A) :
    (∑ i, ∑ j, ⟪z i,z j⟫_ℂ • (star (b i) * b j)) =
      star (∑ i, z i • b i) * ∑ j, z j • b j := by
  rw [star_sum,Finset.sum_mul]
  simp only [Finset.mul_sum,star_smul,smul_mul_assoc,mul_smul_comm,
    smul_smul,RCLike.inner_apply,starRingEnd_apply,mul_comm (z _)]

omit [Group G] in
lemma positive_gram [PartialOrder A] [StarOrderedRing A] (v : I → Space G) (b : I → A) :
    0 ≤ ∑ i, ∑ j, ⟪v i,v j⟫_ℂ • (star (b i) * b j) := by
  have hh (i j : I) := (lp.hasSum_inner (𝕜 := ℂ) (v i) (v j)).smul_const (star (b i) * b j)
  have he := hasSum_sum (s := Finset.univ) (fun i _ =>
    hasSum_sum (s := Finset.univ) (fun j _ => hh i j))
  exact he.nonneg (fun x => by
    rw [scalar_gram (fun i => v i x)]
    exact star_mul_self_nonneg _)

def windowMap (V : G →* A) (f : I → G) : reduced G →ₗ[ℂ] A where
  toFun x := ∑ i, ∑ j, entry (f i) (f j) ((reduced G).subtype x) • (V (f i) * star (V (f j)))
  map_add' x y := by simp only [map_add,add_smul,Finset.sum_add_distrib]
  map_smul' c x := by simp only [map_smul,RingHom.id_apply,Finset.smul_sum,smul_smul,smul_eq_mul]

lemma windowMap_apply (V : G →* A) (f : I → G) (x : reduced G) :
    windowMap V f x =
      ∑ i, ∑ j, entry (f i) (f j) ((reduced G).subtype x) • (V (f i) * star (V (f j))) := rfl

lemma windowMap_gram [PartialOrder A] [StarOrderedRing A] (V : G →* A) (f : I → G) :
    Gram (windowMap V f) := by
  intro n a b
  let v (k : Fin n × I) := (reduced G).subtype (a k.1) (ket (f k.2))
  let c (k : Fin n × I) := star (V (f k.2)) * b k.1
  have h := positive_gram v c
  simp only [Fintype.sum_prod_type,v,c,star_mul,star_star,mul_assoc] at h
  simp only [windowMap_apply,map_mul,map_star,entry_square,Finset.mul_sum,Finset.sum_mul,
    smul_mul_assoc,mul_smul_comm,mul_assoc]
  conv_rhs =>
    enter [2,i]
    rw [Finset.sum_comm]
  exact h

end
end EW
