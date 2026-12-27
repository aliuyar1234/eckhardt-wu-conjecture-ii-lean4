module

public import EW.Match

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section

variable {X Y I : Type} [CommGroup X] [CommGroup Y]

namespace Signs
open scoped Finset
variable {N : Type} [Group N] {A : Type*} [CStarAlgebra A] (s : System N A) (hr : Rich N)
  [Fintype X] [Fintype Y] (d : Signs X) (e : Signs Y)

include hr in
lemma compare (J : Type) [Fintype J] {f : X →* N} (hf : Function.Injective f)
    {a : X} (ha : a*a=1) (S T : Finset X)
    (hs : ∀ i ∈ S, d.χ i a = -1) (ht : ∀ i ∈ T, d.χ i a = -1)
    (h : Fintype.card J * S.card ≤ T.card) :
    ∃ v : J → A, Frame (d.region (s.u.comp f) S) v ∧ (∀ j, v j ∈ s.C) ∧
      ∀ j, d.region (s.u.comp f) T * v j = v j := by
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card (J × S) ≤
    Fintype.card T by simpa only [Fintype.card_prod,Fintype.card_coe] using h)
  let u := s.u.comp f
  have hu (x : X) : u x ∈ unitary A := s.unit _
  have ho := d.atom_orth u hu
  let src : S → X := Subtype.val
  let tgt (w : J × S) : X := (ι w).val
  have hs' : Function.Injective src := Subtype.val_injective
  have ht' : Function.Injective tgt := Subtype.val_injective.comp ι.injective
  have he (w : J × S) : ∃ (z : A) (hz : z ∈ unitary A), z ∈ s.C ∧
      Ad hz (d.atom u (src w.2)) = d.atom u (tgt w) := by
    obtain ⟨g,hg⟩ := d.match_atom ha (hs _ w.2.property) (ht _ (ι w).property) s hr hf
    exact ⟨s.u g,s.unit g,s.mem g,hg⟩
  have hw := many_columns (ho.reindex hs') (ho.reindex ht')
    (fun _ => d.atom_mem u (D := s.C) (fun _ => s.mem _) _)
    (fun w => d.region_sub u hu (ι w).property) he
  simpa only [src,Finset.sum_coe_sort,region,u] using hw

include hr in
lemma compare_joint (J : Type) [Fintype J] (u : X →* N) (v : Y →* N)
    (f : X × Y →* N) (hf : Function.Injective f) (he : ∀ x y, f (x,y) = u x * v y)
    {a : X} (ha : a*a=1) (S : Finset X) (t : X) (T U : Finset Y)
    (hs : ∀ i ∈ S, d.χ i a = -1) (ht : d.χ t a = -1)
    (h : Fintype.card J * Fintype.card X * T.card ≤ U.card) :
    ∃ w : J → A,
      Frame (d.region (s.u.comp u) S * e.region (s.u.comp v) T) w ∧
      (∀ j, w j ∈ s.C) ∧
      ∀ j, (d.atom (s.u.comp u) t * e.region (s.u.comp v) U) * w j = w j := by
  classical
  have hs' : ∀ i ∈ S ×ˢ T, (d.product e).χ i (a,1) = -1 := by
    rintro ⟨x,y⟩ hx
    change d.χ x a * e.χ y 1 = _
    rw [hs _ (Finset.mem_product.mp hx).1,e.one,mul_one]
  have ht' : ∀ i ∈ ({t} : Finset X) ×ˢ U, (d.product e).χ i (a,1) = -1 := by
    rintro ⟨x,y⟩ hx
    have hh : x = t := Finset.mem_singleton.mp (Finset.mem_product.mp hx).1
    change d.χ x a * e.χ y 1 = _
    rw [hh,ht,e.one,mul_one]
  have hc : Fintype.card J * (S ×ˢ T).card ≤ (({t} : Finset X) ×ˢ U).card := by
    rw [Finset.card_product,Finset.card_product,Finset.card_singleton,one_mul,← mul_assoc]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Finset.card_le_univ S))).trans h
  have hh := (d.product e).compare s hr J hf (a := (a,1)) (Prod.ext ha (one_mul _)) _ _ hs' ht' hc
  have hp (x : X) (y : Y) : (s.u.comp f) (x,y) = (s.u.comp u) x * (s.u.comp v) y := by
    rw [MonoidHom.comp_apply,he,map_mul]; rfl
  have ht'' : d.region (s.u.comp u) {t} = d.atom (s.u.comp u) t := Finset.sum_singleton _ _
  simpa only [d.region_product e _ _ _ hp,ht''] using hh

end Signs
end
end EW
