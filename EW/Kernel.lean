module

public import EW.LampCorner

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section

variable {N : Type} [Group N] {A : Type*} [CStarAlgebra A]

lemma full_fixed [IsSimpleGroup N] (f : N →* A) (x : A) {a : N} (ha : a ≠ 1)
    (h : ∀ g, f a * (f g*x) = f g*x) : ∀ g, f g*x = x := by
  let M : Subgroup N := {
    carrier := {u | ∀ g, f u * (f g*x) = f g*x}
    one_mem' := fun g => by rw [map_one,one_mul]
    mul_mem' := fun {y z} hy hz g => by rw [map_mul,mul_assoc,hz g,hy g]
    inv_mem' := fun {y} hy g => by
      have hh := congrArg (f y⁻¹ * ·) (hy g)
      rw [← mul_assoc,← map_mul f,inv_mul_cancel,map_one,one_mul] at hh
      exact hh.symm }
  have : M.Normal := by
    refine ⟨fun y hy z g => ?_⟩
    have hh := hy (z⁻¹ * g)
    rw [map_mul f,mul_assoc] at hh
    rw [map_mul f,map_mul f,mul_assoc,mul_assoc,hh,← mul_assoc,← map_mul f,mul_inv_cancel,
      map_one,one_mul]
  have htop : M = ⊤ := (IsSimpleGroup.eq_bot_or_eq_top_of_normal M).resolve_left fun e =>
    ha (Subgroup.mem_bot.mp (show a ∈ (⊥ : Subgroup N) from e ▸ (show a ∈ M from h)))
  intro g
  have hm : g ∈ M := by rw [htop]; exact Subgroup.mem_top _
  simpa only [map_one,one_mul] using hm 1

lemma injective_unit {D : StarSubalgebra ℂ A} [FiniteDimensional ℂ D] {z : A}
    (hz : z ∈ D) (h : ∀ x : A, z*x = 0 → x = 0) : IsUnit z := by
  let L := LinearMap.mulLeft ℂ (⟨z,hz⟩ : D)
  have he : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    exact Subtype.ext (h _ (congrArg Subtype.val hx))
  obtain ⟨y,hy⟩ := LinearMap.injective_iff_surjective.mp he 1
  have hh : z*y.val=1 := congrArg Subtype.val hy
  exact isUnit_iff_exists.mpr ⟨y.val,hh,sub_eq_zero.mp (h _
    (by rw [mul_sub,← mul_assoc,hh,one_mul,mul_one,sub_self]))⟩

lemma kernel_sum {I : Type*} [Fintype I] (v : I → A) {x : A}
    (h : (∑ i, star (v i)*v i)*x = 0) (i : I) : v i*x=0 := by
  let := CStarAlgebra.spectralOrder A
  let := CStarAlgebra.spectralOrderedRing A
  have he := congrArg (star x * ·) h
  have h' : (∑ i, star (v i*x)*(v i*x)) = 0 := by
    simpa only [Finset.sum_mul,Finset.mul_sum,mul_zero,star_mul,mul_assoc] using he
  exact column_zero (fun i => v i*x) h'.le i

namespace Lamps
variable {F K : Subgroup N} [Fintype F] [Fintype K] (l : Lamps F) (s : System N A)
    (hl : ∀ g, l.u g ∈ K)

def Y (K : Subgroup N) [Fintype K] : A :=
  ∑ g : K, star (s.u g.val) * l.b s * s.u g.val

include hl in
lemma Y_mem : l.Y s K ∈ s.D K := sum_mem fun g _ =>
  (s.D K).mul_mem ((s.D K).mul_mem ((s.D K).star_mem' (s.memD g.property)) (l.b_mem s hl))
    (s.memD g.property)

include hl in
lemma Y_support : l.Y s K * s.p K = l.Y s K := by
  unfold Y
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro g _
  rw [mul_assoc,← (s.p_comm K (s.memD g.property)).eq,← mul_assoc, mul_assoc (star _),
    (s.p_proj K).sub_rev (l.b_proj s) (l.pb s hl)]

include hl in
lemma Y_invertible [IsSimpleGroup K] : IsUnit (l.Y s K + s.e K) := by
  apply injective_unit (D := s.D K) ((s.D K).add_mem (l.Y_mem s hl) (s.e_mem K))
  intro x hx
  let w (i : Option K) := match i with
    | none => s.e K
    | some g => l.b s * s.u g.val
  have hw : (∑ i : Option K, star (w i)*w i) = l.Y s K + s.e K := by
    rw [Fintype.sum_option,add_comm]
    simp only [w,Y,(s.e_proj K).star_eq,(s.e_proj K).idem,star_mul,(l.b_proj s).star_eq]
    congr 1
    apply Finset.sum_congr rfl
    intro g _
    rw [mul_assoc,← mul_assoc (l.b s),(l.b_proj s).idem,mul_assoc]
  have hh := kernel_sum w (x := x) (by rwa [hw])
  have he : s.e K * x = 0 := hh none
  let a' : K := ⟨l.a,hl _⟩
  have hne : a' ≠ 1 := fun e => l.a_ne (congrArg Subtype.val e)
  have hg (g : K) : s.u g.val * x = x := by
    apply full_fixed (s.u.comp K.subtype) x hne _ g
    intro y
    apply l.a_fixed s
    rw [← mul_assoc]
    exact hh (some y)
  rw [s.e_avg,avg_mul] at he
  simpa only [hg,avg_const] using he

end Lamps
end
end EW
