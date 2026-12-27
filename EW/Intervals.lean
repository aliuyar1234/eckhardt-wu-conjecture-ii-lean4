module

public import EW.Select

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW.Stage
noncomputable section

lemma j_inc {k n : ℕ} (h : k ≤ n) (x : B k) : j n (inc h x) = j k x := by
  induction n, h using Nat.le_induction with
  | base => rw [inc_refl]
  | succ n hn ih => rw [inc_succ hn, j_step, ih]

lemma j_lifts {k n : ℕ} (h : k ≤ n) {x : B n} :
    j n x ∈ (j k).range ↔ x ∈ (inc h).range := by
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨y,j_inj n ((j_inc h y).trans hy)⟩
  · rintro ⟨y,rfl⟩
    exact ⟨y,(j_inc h y).symm⟩

lemma t_power {n m : ℕ} (h : m ≤ n) {x : H}
    (hx : ∀ i < m, (α^i) x ∈ (j (n-1)).range) :
    (α^m) x = j n (t n^m) * x * (j n (t n^m))⁻¹ := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain _|n := n
    · omega
    rw [pow_succ',MulAut.mul_apply,j_implement (hx m (by omega))]
    have h' := ih (by omega) (fun i hi => hx i (by omega))
    rw [h',pow_succ', map_mul, mul_inv_rev]
    simp only [mul_assoc]
    rfl

lemma avoid_power {n k : ℕ} (hn : k ≤ n) {r : ℕ} (hr : 0 < r)
    (hu : r * Fintype.card (B k) ≤ n) : t n ^ r ∉ (inc hn).range := by
  rintro ⟨p,hp⟩
  have he : t n ^ (r * Fintype.card (B k)) = 1 := by
    rw [pow_mul, ← hp, ← map_pow, pow_card_eq_one, map_one]
  obtain ⟨b,hb⟩ := escape
  obtain ⟨i,hi⟩ : ∃ i, r * Fintype.card (B k) = i+1 :=
    Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos hr Fintype.card_pos).ne'
  rw [hi] at he hu
  have h := t_power (x := j 0 b) hu
    (fun j hj => j_mono (by omega) (orbit_mem j b))
  rw [he,map_one,one_mul,inv_one,mul_one] at h
  exact hb i (h.symm ▸ (j_mono (Nat.zero_le i) (show j 0 b ∈ (j 0).range from ⟨b,rfl⟩)))

lemma bands_ne {n k : ℕ} (hn : k ≤ n) {i j : ℕ} (h : i < j)
    (hu : j * Fintype.card (B k) ≤ n) (a b : B k) :
    t n ^ i * inc hn a ≠ t n ^ j * inc hn b := by
  intro he
  have hj : j = i+(j-i) := by omega
  have ht : inc hn a = t n^(j-i)*inc hn b := by
    rw [hj,pow_add,mul_assoc] at he
    exact mul_left_cancel he
  apply avoid_power hn (show 0 < j-i by omega) ((Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans hu)
  exact ⟨a * b⁻¹,by rw [map_mul,map_inv,ht,mul_inv_cancel_right]⟩

lemma bands_inj {n k : ℕ} (hn : k ≤ n) {r : ℕ} (hu : r * Fintype.card (B k) ≤ n) :
    Function.Injective (fun w : Fin r × B k => t n^w.1.val * inc hn w.2) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ he
  dsimp only at he
  rcases Nat.lt_trichotomy i.val j.val with h | h | h
  · exact (bands_ne hn h ((Nat.mul_le_mul_right _ j.isLt.le).trans hu) a b he).elim
  · have := Fin.ext h
    subst j
    exact Prod.ext rfl (inc_inj hn (mul_left_cancel he))
  · exact (bands_ne hn h ((Nat.mul_le_mul_right _ i.isLt.le).trans hu) b a he.symm).elim

end
end EW.Stage
