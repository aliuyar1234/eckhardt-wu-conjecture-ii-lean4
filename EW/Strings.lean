module

public import EW.Sites

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW.Stage
noncomputable section
open scoped Classical

lemma to_region (K : Subgroup H) [Finite K] (r : ℕ) :
    ∃ d k : ℕ, ∀ x : K, (α^d) x.val ∈ (j k).range ∧
      ∀ i : Fin r, (α ^ i.val)⁻¹ ((α^d) x.val) ∈ (j k).range := by
  let f (z : K ⊕ Fin r × K) := Sum.elim Subtype.val
    (fun p : Fin r × K => (α^p.1.val)⁻¹ p.2.val) z
  obtain ⟨d,hd⟩ := into_positive f
  refine ⟨d,2*d,fun x => ⟨hd (.inl x),fun i => ?_⟩⟩
  have he : Commute ((α^i.val)⁻¹) (α^d) := (((Commute.refl α).pow_left i.val).pow_right d).inv_left
  rw [← MulAut.mul_apply,he.eq,MulAut.mul_apply]
  exact hd (.inr (i,x))

theorem strings : Strings α where
  strings A _ _ r K _ := by
    let := Fintype.ofFinite A
    obtain ⟨d,k,hk⟩ := to_region K r
    obtain ⟨n,R,hr,ht,hc⟩ := region_exists k r A
    let u : MulAut H := α^d
    let f := (j (n+1)).comp R.band
    have hf (w : Fin r → A) : u (u.symm.toMonoidHom (f w)) = j (n+1) (R.band w) :=
      u.apply_symm_apply _
    have hl (x : K) : ∃ a : B n, j n a = u x.val := j_mono (by omega) (hk x).1
    refine ⟨u.symm.toMonoidHom.comp f,?_,?_,?_⟩
    · rintro ⟨x,v⟩ ⟨y,w⟩ he
      obtain ⟨a,ha⟩ := hl x
      obtain ⟨b,hb⟩ := hl y
      have hh := congrArg u he
      dsimp only [MonoidHom.comp_apply] at hh
      rw [map_mul,map_mul,hf,hf,← ha,← hb,← j_step n a,← j_step n b,← map_mul,← map_mul] at hh
      have he' : (a,v) = (b,w) := R.independence (j_inj _ hh)
      have h : x = y := Subtype.ext (u.injective
        (ha.symm.trans ((congrArg (j n) (congrArg Prod.fst he')).trans hb)))
      have hw := congrArg Prod.snd he'
      exact Prod.ext h hw
    · intro x hx w
      obtain ⟨a,ha⟩ := hl ⟨x,hx⟩
      change j n a = u x at ha
      apply u.injective
      rw [map_mul,map_mul,MonoidHom.comp_apply,hf,← ha,← j_step n a,← map_mul,← map_mul]
      exact congrArg (j (n+1)) (hc a (by rw [ha]; exact (hk ⟨x,hx⟩).2) w).eq
    · intro i l hi a
      apply u.injective
      have hu : Commute u α := (Commute.refl α).pow_left d
      rw [← MulAut.mul_apply,hu.eq,MulAut.mul_apply,MonoidHom.comp_apply,hf,MonoidHom.comp_apply,hf]
      have hp := R.on_deck (Pi.mulSingle i a)
      have h := R.transport (t (n+1)) (ht i l hi) a
      rw [sh_deck _ hp,h,mul_inv_cancel_right]

end
end EW.Stage
