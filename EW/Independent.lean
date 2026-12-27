module

public import EW.FrameMean

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section

variable {N : Type} [Group N] {A : Type*} [CStarAlgebra A]

variable {X Y : Type} [Group X] [Group Y] {K L : Subgroup N}

structure Independent (K : Subgroup N) (v : Y →* N) : Prop where
  inj : Function.Injective (fun w : K × Y => w.1.val * v w.2)
  central : ∀ g ∈ K, ∀ y, Commute g (v y)

namespace Independent
variable {v : Y →* N} (h : Independent K v)
include h

lemma smaller (e : L ≤ K) : Independent L v := by
  refine ⟨?_,fun g hg => h.central g (e hg)⟩
  rintro ⟨a,x⟩ ⟨b,y⟩ hh
  have he : (Subgroup.inclusion e a,x) = (Subgroup.inclusion e b,y) := h.inj hh
  have he' := congrArg Prod.snd he
  exact Prod.ext (Subgroup.inclusion_injective e (congrArg Prod.fst he)) he'

lemma join {u : X →* N} (hu : Function.Injective u) (hk : ∀ x, u x ∈ K) :
    ∃ f : X × Y →* N, Function.Injective f ∧ ∀ x y, f (x,y) = u x * v y := by
  let f : X × Y →* N := {
    toFun w := u w.1 * v w.2
    map_one' := by simp
    map_mul' w z := by
      simp only [Prod.fst_mul,Prod.snd_mul,map_mul]
      exact (h.central _ (hk z.1) w.2).mul_mul_mul_comm _ _ }
  refine ⟨f,?_,fun _ _ => rfl⟩
  rintro ⟨a,x⟩ ⟨b,y⟩ he
  let U := u.codRestrict K hk
  have hh : (U a,x) = (U b,y) := h.inj he
  have h' := congrArg Prod.snd hh
  have ha := congrArg Prod.fst hh
  exact Prod.ext (hu (congrArg Subtype.val ha)) h'

lemma implement [Finite K] [Finite Y] (hr : Rich N) (e : MulAut Y) :
    ∃ w : N, (∀ g ∈ K, Commute w g) ∧ ∀ y, w*v y*w⁻¹ = v (e y) := by
  obtain ⟨f,hi,hf⟩ := h.join K.subtype_injective (fun x => x.property)
  let a := MulEquiv.prodCongr (MulEquiv.refl K) e
  obtain ⟨w,hw⟩ := hr.hom _ f (f.comp a.toMonoidHom) hi (hi.comp a.injective)
  have he (x : K) (y : Y) : w*(x.val*v y) = (x.val*v (e y))*w := by
    have hh := hw (x,y)
    change w*f (x,y) = f (x,e y)*w at hh
    rwa [hf,hf] at hh
  refine ⟨w,fun g hg => ?_,fun y => ?_⟩
  · rw [commute_iff_eq]
    simpa only [map_one,mul_one] using he ⟨g,hg⟩ 1
  · have hh : w*v y = v (e y)*w := by simpa using he 1 y
    rw [hh,mul_inv_cancel_right]

end Independent

namespace FreeBits
open scoped Classical
variable {B : Type} [CommGroup B] [Fintype B] {v : B →* N} (h : Independent K v)
  (s : System N A) (d : Signs B)
include h

lemma region_comm (T : Finset B) (x : A) (hx : x ∈ s.D K) :
    Commute (d.region (s.u.comp v) T) x := by
  apply s.comm_D K _ hx
  intro g hg
  apply Commute.symm
  apply d.region_comm
  intro y
  rw [MonoidHom.comp_apply,commute_iff_eq,← map_mul s.u,← map_mul s.u,(h.central g hg y).eq]

lemma compare (hr : Rich N) {F : Subgroup N} [Fintype F] [Fintype K] [IsSimpleGroup K]
    (l : Lamps F) (hF : F ≤ K) (hl : ∀ g, l.u g ∈ K)
    (T U : Finset B) (hc : Fintype.card K * Fintype.card (Bits F) * T.card ≤ U.card) :
    ∃ y ∈ s.C, Initial (s.p K * d.region (s.u.comp v) T) y ∧
      (s.p K * d.region (s.u.comp v) U) * y = y ∧ ∀ g ∈ F, Commute y (s.u g) := by
  classical
  obtain ⟨f,hf,he⟩ := h.join l.inj hl
  have hs (i : Bits F) (hi : i ∈ Lamps.neg F) : (Signs.bit.pi F).χ i (Lamps.flip F) = -1 := by
    rw [Lamps.flip,Signs.bit_single]
    exact (Finset.mem_filter.mp hi).2
  have ht : (Signs.bit.pi F).χ (Lamps.flip F) (Lamps.flip F) = -1 :=
    (Signs.bit_single _ _).trans Lamps.flip_at
  obtain ⟨w,hw,hin,hq⟩ := (Signs.bit.pi F).compare_joint s hr d K l.u v f hf he Lamps.flip_sq
    (Lamps.neg F) (Lamps.flip F) T U hs ht hc
  have hp (S : Finset B) := d.region_proj (s.u.comp v) (fun _ => s.unit _) S
  obtain ⟨y,hy,hi,hy'⟩ := l.full_move s hl (hp T) (region_comm h s d T) hw hin hq
  exact l.symmetric_move s hF hl (hp U) (region_comm h s d T) (region_comm h s d U) hy hi hy'

end FreeBits
end
end EW
