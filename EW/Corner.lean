module

public import EW.Implement

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section

variable {N : Type} [Group N] {A : Type*} [CStarAlgebra A]

namespace System
variable (s : System N A) (K : Subgroup N) [Finite K]

def e : A := @avg A _ K (Fintype.ofFinite K) (fun x => s.u x.val)
def p : A := 1 - s.e K

lemma e_avg [Fintype K] : s.e K = avg (fun x : K => s.u x.val) := by
  unfold e
  rw [Subsingleton.elim (Fintype.ofFinite K) (inferInstance : Fintype K)]

lemma e_mem : s.e K ∈ s.D K := by
  let := Fintype.ofFinite K
  rw [e_avg]
  exact avg_in (fun i => s.memD i.property)

lemma p_mem : s.p K ∈ s.D K := (s.D K).sub_mem (s.D K).one_mem (s.e_mem K)

lemma e_left {x : N} (hx : x ∈ K) : s.u x * s.e K = s.e K := by
  let := Fintype.ofFinite K
  rw [e_avg,mul_avg]
  apply avg_eq (Equiv.mulLeft (⟨x,hx⟩ : K))
  intro i
  exact (map_mul s.u x i.val).symm

lemma e_right {x : N} (hx : x ∈ K) : s.e K * s.u x = s.e K := by
  let := Fintype.ofFinite K
  rw [e_avg,avg_mul]
  apply avg_eq (Equiv.mulRight (⟨x,hx⟩ : K))
  intro i
  exact (map_mul s.u i.val x).symm

lemma e_proj : IsStarProjection (s.e K) := by
  let := Fintype.ofFinite K
  constructor
  · rw [IsIdempotentElem]
    calc
      s.e K * s.e K = avg (fun i : K => s.u i.val * s.e K) := by rw [← avg_mul,← e_avg]
      _ = avg (fun _ : K => s.e K) := by
        congr 1; funext i; exact s.e_left K i.property
      _ = s.e K := avg_const _
  · rw [IsSelfAdjoint,e_avg,star_avg]
    apply avg_eq (Equiv.inv K)
    intro i
    exact (unit_inv s.unit i.val).symm

lemma p_proj : IsStarProjection (s.p K) := (s.e_proj K).one_sub

omit [Finite K] in
lemma comm_D {x : A} (h : ∀ g ∈ K, Commute x (s.u g)) {y : A} (hy : y ∈ s.D K) :
    Commute x y :=
  commute_lin _ _ (fun g : K => h _ g.property) hy

lemma e_comm {x : A} (hx : x ∈ s.D K) : Commute (s.e K) x :=
  s.comm_D K (fun _ hg => (s.e_right K hg).trans (s.e_left K hg).symm) hx

lemma p_comm {x : A} (hx : x ∈ s.D K) : Commute (s.p K) x :=
  (Commute.one_left _).sub_left (s.e_comm K hx)

lemma p_left {g : N} (hg : g ∈ K) : s.p K * (s.u g-1) = s.u g-1 := by
  rw [p,sub_mul,one_mul,mul_sub,s.e_right K hg,mul_one,sub_self,sub_zero]

lemma p_right {g : N} (hg : g ∈ K) : (s.u g-1)*s.p K = s.u g-1 := by
  rw [p,mul_sub,mul_one,sub_mul,s.e_left K hg,one_mul,sub_self,sub_zero]

lemma e_mono {L : Subgroup N} [Finite L] (h : K ≤ L) : s.e K * s.e L = s.e L := by
  let := Fintype.ofFinite K
  rw [e_avg,avg_mul]
  simp only [fun i : K => s.e_left L (h i.property),avg_const]

lemma p_mono {L : Subgroup N} [Finite L] (h : K ≤ L) : s.p L * s.p K = s.p K := by
  have he := (s.e_proj K).sub_rev (s.e_proj L) (s.e_mono K h)
  rw [p,p,sub_mul,mul_sub (s.e L),mul_one,he,sub_self,sub_zero,one_mul]

lemma sub_comm {L : Subgroup N} (h : L ≤ K) {x : A} (hx : x ∈ s.D L) : Commute (s.p K) x :=
  s.p_comm K (coeff_mono s.u s.unit h hx)

end System
end
end EW
