module

public import EW.Compare

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section

variable {N : Type} [Group N] {A : Type*} [CStarAlgebra A]

open SemidirectProduct
open scoped Classical

variable {F : Subgroup N}

def reorder {I X : Type} [Group X] (e : Equiv.Perm I) : MulAut (I → X) :=
  MulEquiv.arrowCongr e (MulEquiv.refl X)

lemma reorder_apply {I X : Type} [Group X] (e : Equiv.Perm I) (x : I → X) (i : I) :
    reorder e x i = x (e.symm i) := rfl

lemma reorder_single {I X : Type} [Group X] [DecidableEq I] (e : Equiv.Perm I) (i : I) (x : X) :
    reorder e (Pi.mulSingle i x : I → X) = Pi.mulSingle (e i) x := by
  funext j
  simp only [reorder_apply,Pi.mulSingle_apply,e.symm_apply_eq]

lemma reorder_dual {I X : Type} [Fintype I] [CommGroup X] (d : Signs X)
    (e : Equiv.Perm I) (x y : I → X) :
    (d.pi I).χ (reorder e x) (reorder e y) = (d.pi I).χ x y :=
  Equiv.prod_comp e.symm (fun i => d.χ (x i) (y i))

def shiftLamps (F : Type) [Group F] : F →* MulAut (Bits F) where
  toFun x := reorder (Equiv.mulLeft x)
  map_one' := by
    apply MulEquiv.ext
    intro w
    funext j
    change w ((1:F)⁻¹*j) = w j
    rw [inv_one,one_mul]
  map_mul' x y := by
    apply MulEquiv.ext
    intro w
    funext j
    change w ((x*y)⁻¹*j) = w (y⁻¹*(x⁻¹*j))
    rw [mul_inv_rev,mul_assoc]

structure Lamps (F : Subgroup N) where
  u : Bits F →* N
  inj : Function.Injective u
  perm : ∀ (x : F) (z : Bits F), x.val * u z * x.val⁻¹ = u (shiftLamps F x z)

lemma lamps_exist (hr : Rich N) (F : Subgroup N) [Finite F] : Nonempty (Lamps F) := by
  have : Finite (Bits F ⋊[shiftLamps F] F) := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  obtain ⟨g,hg,h⟩ := hr.extend (f := F.subtype) F.subtype_injective
    (i := inr (φ := shiftLamps F)) inr_injective
  refine ⟨⟨g.comp inl,hg.comp inl_injective,?_⟩⟩
  intro x z
  have he := congrArg g (inl_aut (φ := shiftLamps F) x z)
  rw [map_mul g,map_mul g,map_inv inr,map_inv g,h] at he
  exact he.symm

namespace Lamps

variable (l : Lamps F) (s : System N A) [Fintype F]

def flip (F : Subgroup N) : Bits F := Pi.mulSingle (1:F) (-1)
def neg (F : Subgroup N) [Fintype F] : Finset (Bits F) :=
  Finset.univ.filter (fun x => x 1 = -1)
def a := l.u (flip F)
def b := (Signs.bit.pi F).region (s.u.comp l.u) (neg F)
def d := (Signs.bit.pi F).atom (s.u.comp l.u) (flip F)

omit [Fintype F] in
lemma flip_at : flip F 1 = -1 := Pi.mulSingle_eq_same _ _

omit [Fintype F] in
lemma flip_sq : flip F * flip F = 1 := by
  funext i
  exact Int.units_mul_self _

omit [Fintype F] in
lemma a_ne : l.a ≠ 1 := by
  intro he
  have hh : flip F = 1 := l.inj (he.trans (map_one l.u).symm)
  have he' := congrFun hh 1
  rw [flip_at,Pi.one_apply] at he'
  exact absurd he' (by decide)

lemma b_proj : IsStarProjection (l.b s) :=
  (Signs.bit.pi F).region_proj _ (fun _ => s.unit _) _

lemma d_proj : IsStarProjection (l.d s) :=
  (Signs.bit.pi F).atom_proj _ (fun _ => s.unit _) _

lemma bd : l.b s * l.d s = l.d s :=
  (Signs.bit.pi F).region_sub _ (fun _ => s.unit _) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,flip_at⟩)

lemma d_shift (x : F) : Ad (s.unit x.val) (l.d s) =
    (Signs.bit.pi F).atom (s.u.comp l.u) (Pi.mulSingle x (-1)) := by
  let e : Equiv.Perm F := Equiv.mulLeft x
  have he : reorder e (flip F) = Pi.mulSingle x (-1) := by
    rw [flip,reorder_single,show e 1 = x from mul_one _]
  rw [← he]
  apply (Signs.bit.pi F).atom_transport _ _ (reorder e).toEquiv
  · intro y
    rw [MonoidHom.comp_apply,ad_group s.unit,l.perm]
    rfl
  · exact reorder_dual _ _ _

lemma d_orth : Orth (fun x : F => Ad (s.unit x.val) (l.d s)) := by
  simp only [l.d_shift s]
  apply ((Signs.bit.pi F).atom_orth (s.u.comp l.u) (fun _ => s.unit _)).reindex
  intro x y he
  by_contra hn
  have h := congrFun he x
  dsimp only at h
  rw [Pi.mulSingle_eq_same,Pi.mulSingle_eq_of_ne hn] at h
  exact absurd h (by decide)

end Lamps
end
end EW
