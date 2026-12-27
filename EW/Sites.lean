module

public import EW.Region
public import EW.Rich

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section
open scoped Classical
open Equiv Equiv.Perm

structure Strings {N : Type} [Group N] (α : MulAut N) : Prop where
  strings (A : Type) [Group A] [Finite A] (r : ℕ) (K : Subgroup N) [Finite K] :
    ∃ f : (Fin r → A) →* N, Function.Injective (fun w : K × (Fin r → A) => w.1.val * f w.2) ∧
      (∀ x ∈ K, ∀ w, Commute x (f w)) ∧
      ∀ (i j : Fin r), j.val = i.val + 1 → ∀ a : A,
        α (f (Pi.mulSingle i a)) = f (Pi.mulSingle j a)

namespace Stage

lemma j_pow {k : ℕ} {x : H} (hx : x ∈ (j k).range) (i : ℕ) :
    (α^i) x ∈ (j (k+i)).range := by
  induction i with
  | zero => rw [pow_zero]; exact hx
  | succ i ih => rw [pow_succ',MulAut.mul_apply]; exact j_next ih

lemma position_exists (k r : ℕ) (A : Type) [Fintype A] :
    ∃ n : ℕ, ∃ h : k ≤ n, k+r ≤ n ∧ ∃ y : A → B n,
      Function.Injective (fun w : (Fin r × B k) × A =>
        t n^w.1.1.val * inc h w.1.2 * y w.2) ∧
      ∀ i : Fin r, ∀ p : B k, ∀ a, t n^i.val * inc h p * y a ∉ deck (stage n) := by
  let u := r * Fintype.card (B k)
  let N := k + r + u + u*(1 + u*Fintype.card A)
  let n := N + 1
  have hn : k ≤ n := by unfold n N; omega
  have hu : u ≤ n := by unfold n N; omega
  have hh : u * (1+u*Fintype.card A) < Fintype.card (stage n) :=
    lt_of_lt_of_le (b := N+16) (by unfold N; omega) (lower N)
  have hc : Fintype.card (Fin r × B k) *
      (Nat.card (deck (stage n)) + Fintype.card (Fin r × B k) * Fintype.card A) <
      Fintype.card (B n) := by
    rw [Fintype.card_prod,Fintype.card_fin]
    exact lt_of_lt_of_le (size_bound Nat.card_pos hh) (deck_size (L := stage n))
  obtain ⟨y,hy,hz⟩ := choose_columns (deck (stage n)) _ (bands_inj hn hu) hc
  exact ⟨n,hn,by unfold n N; omega,y,hy,fun i p a => hz (i,p) a⟩

lemma region_exists (k r : ℕ) (A : Type) [Group A] [Fintype A] [DecidableEq A] :
    ∃ n : ℕ, ∃ R : Region (B k) (B n) A (Fin r), k + r ≤ n ∧
      (∀ i l : Fin r, l.val = i.val+1 → ∀ p a,
        (t (n+1)).val (3,R.pos p i a) = (3,R.pos p l a)) ∧
      (∀ x : B n, (∀ i : Fin r, (α ^ i.val)⁻¹ (j n x) ∈ (j k).range) →
        ∀ w, Commute (step n x) (R.band w)) := by
  obtain ⟨n,hk,hr,y,hy,hz⟩ := position_exists k r A
  let R : Region (B k) (B n) A (Fin r) := {
    pos := fun p i a => t n^i.val * inc hk p * y a
    inj := by
      rintro ⟨p,i,a⟩ ⟨q,l,b⟩ he
      have hh : ((i,p),a) = ((l,q),b) := hy he
      cases hh
      rfl
    he := (stage k).next.even }
  refine ⟨n,R,hr,?_,?_⟩
  · intro i l hi p a
    have hh := (stage n).gadget.last_fixed (hz i p a)
    change (reg (B n) (t n)).val ((stage n).gadget.switches.val
      (3,t n^i.val * inc hk p * y a)) = (3,t n^l.val * inc hk p * y a)
    rw [hh,reg_apply,hi,pow_succ',mul_assoc,mul_assoc,mul_assoc]
  · intro x hx w
    apply R.central
    intro i
    obtain ⟨d,hd⟩ := hx i
    have hw : (α ^ i.val) (j k d) = j n x := by rw [hd,MulAut.apply_inv_self]
    have ht := t_power (x := j k d) (show i.val ≤ n by omega)
      (fun z hz => j_mono (by omega) (j_pow (show j k d ∈ (j k).range from ⟨_,rfl⟩) z))
    have ht' : x * t n^i.val = t n^i.val * inc hk d := by
      apply j_inj n
      rw [map_mul,map_mul,j_inc,← hw,ht,inv_mul_cancel_right]
    refine ⟨d,fun p a => ?_⟩
    dsimp only [R]
    rw [map_mul,← mul_assoc,← mul_assoc,ht']
    simp only [mul_assoc]

lemma sh_deck {n : ℕ} (p : B (n+1)) (hp : p ∈ deck (stage (n+1))) :
    α (j (n+1) p) = j (n+1) (t (n+1) * p * (t (n+1))⁻¹) := by
  have hh := (stage (n+1)).gadget.central p hp
  rw [← j_sh, ← j_step (n+1) (t (n+1)*p*(t (n+1))⁻¹)]
  apply congrArg
  change t (n+2) * step (n+1) p * (t (n+2))⁻¹ =
    step (n+1) (t (n+1) * p * (t (n+1))⁻¹)
  rw [show t (n+2) = step (n+1) (t (n+1)) * sw (n+1) from rfl, mul_inv_rev,
    mul_assoc (step (n+1) (t (n+1)))]
  unfold sw step
  rw [hh.eq]
  simp only [map_mul,map_inv,mul_assoc,mul_inv_cancel_left]

end Stage
end
end EW
