module

public import EW.Trace

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section
open scoped CStarAlgebra ComplexOrder

variable {A B : Type*} [CStarAlgebra A]
  [CStarAlgebra B]

def geo (v : A) : ℕ → A := Nat.rec (motive := fun _ => A) 0 (fun _ x => 1 + v*x)

lemma geo_zero (v : A) : geo v 0 = 0 := rfl
lemma geo_succ (v : A) (n : ℕ) : geo v (n+1) = 1 + v * geo v n := rfl

variable {E : A →ₗ[ℂ] B} {v : A}

lemma geo_right (v : A) (n : ℕ) : geo v (n+1) = geo v n + v^n := by
  induction n with
  | zero => simp [geo_succ,geo_zero]
  | succ n ih =>
    rw [geo_succ,ih,pow_succ',mul_add,← add_assoc,← geo_succ,ih]

lemma geo_commutes {x : A} (h : Commute x v) (m : ℕ) : Commute x (geo v m) := by
  induction m with
  | zero => rw [geo_zero]; exact Commute.zero_right _
  | succ m ih => rw [geo_succ]; exact (Commute.one_right _).add_right (h.mul_right ih)

variable (hv : v ∈ unitary A) (hp : ∀ n : ℕ, E (v^(n+1)) = 0)
variable (hu : E 1 = 1) (hs : ∀ x, E (star x) = star (E x))

include hv hp in
lemma geo_high (n : ℕ) : E (star (geo v n) * v^n) = 0 := by
  induction n with
  | zero => simp [geo_zero]
  | succ n ih =>
    rw [geo_succ,star_add,star_one,star_mul,add_mul,one_mul,map_add,hp,zero_add,pow_succ',
      mul_assoc,← mul_assoc (star v),show star v * v = 1 from hv.1,one_mul,ih]

include hp hu in
lemma geo_avg (n : ℕ) : E (geo v (n+1)) = 1 := by
  induction n with
  | zero => simpa [geo_succ,geo_zero] using hu
  | succ n ih => rw [geo_right,map_add,hp,add_zero,ih]

include hp hv hu hs in
lemma geo_norm (n : ℕ) : E (star (geo v n) * geo v n) = (n:ℂ) • (1:B) := by
  induction n with
  | zero => simp [geo_zero]
  | succ n ih =>
    have h : star (v ^ n) * v ^ n = 1 := ((unitary A).pow_mem hv n).1
    have hh : E (star (v^n) * geo v n) = 0 := by
      have := hs (star (geo v n)*v^n)
      rwa [star_mul,star_star,geo_high hv hp,star_zero] at this
    rw [geo_right,star_add,add_mul,mul_add,mul_add,h,map_add,map_add,map_add,hh,
      geo_high hv hp,ih,hu,zero_add,add_zero,Nat.cast_succ,add_smul,one_smul]

include hp hv hu hs in
lemma geo_shift (n : ℕ) :
    E (star (geo v (n+1)) * v * geo v (n+1)) = (n:ℂ) • (1:B) := by
  have he : v * geo v (n+1) = (geo v (n+1) + v^(n+1)) - 1 := by
    rw [← geo_right,show geo v (n+1+1) = 1+v*geo v (n+1) from rfl,add_sub_cancel_left]
  rw [mul_assoc,he,mul_sub,mul_add,map_sub,map_add,geo_high hv hp,geo_norm hv hp hu hs,
    mul_one,hs,geo_avg hp hu,star_one,add_zero,Nat.cast_succ,add_smul,one_smul,add_sub_cancel_right]

lemma phase_unit {z : ℂ} (hz : ‖z‖ = 1) : z ∈ unitary ℂ := by
  have h : star z * z = 1 := by rw [Complex.star_def,Complex.conj_mul',hz]; simp
  exact ⟨h,by rw [mul_comm,h]⟩

lemma phase_mul {z : ℂ} (hz : z ∈ unitary ℂ) (h : v ∈ unitary A) : z • v ∈ unitary A := by
  constructor
  · rw [star_smul,smul_mul_assoc,mul_smul_comm,smul_smul,show star z*z=1 from hz.1,
      one_smul,show star v*v=1 from h.1]
  · rw [star_smul,smul_mul_assoc,mul_smul_comm,smul_smul,show z*star z=1 from hz.2,
      one_smul,show v*star v=1 from h.2]

def compress (E : A →ₗ[ℂ] B) (x : A) (r : ℝ) : A →ₗ[ℂ] B :=
  (r:ℂ) • (E.comp ((LinearMap.mulRight ℂ x).comp (LinearMap.mulLeft ℂ (star x))))

lemma compress_apply (x y : A) (r : ℝ) : compress E x r y = (r:ℂ) • E (star x * y * x) := rfl

lemma compress_gram [PartialOrder B] [StarOrderedRing B] (h : Gram E) (x : A) {r : ℝ} (hr : 0 ≤ r) :
    Gram (compress E x r) := by
  intro n a b
  simp only [compress_apply,mul_smul_comm,smul_mul_assoc,← Finset.smul_sum,Complex.coe_smul]
  apply smul_nonneg hr
  have hh := h n (fun i => a i * x) b
  simpa only [star_mul,mul_assoc] using hh

end
end EW
