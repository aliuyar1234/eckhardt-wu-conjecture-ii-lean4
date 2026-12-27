module

public import EW.NoGrowth
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW.Marker
noncomputable section
open scoped Classical

abbrev Words (A : Type) (n : ℕ) := Fin n → A
variable {A : Type} [One A] {n l L i j : ℕ}

def read (x : Words A n) (i : ℕ) := if hi : i < n then x ⟨i,hi⟩ else 1

lemma read_lt (x : Words A n) {i : ℕ} (hi : i < n) :
    read x i = x ⟨i,hi⟩ := dite_eq_left hi

def Good (l L i : ℕ) (x : Words A n) : Prop :=
  ∃ d, l ≤ d ∧ d < L ∧ l ∣ d ∧ read x (i+d) = 1 ∧ ∀ j < d, read x (i+j) ≠ 1

lemma incompatible {x : Words A n} (hi : i < l) (hj : j < l) (hij : i < j)
    (h : Good l L i x) (h' : Good l L j x) : False := by
  obtain ⟨d,hd,_,hdiv,hx,hb⟩ := h
  obtain ⟨e,he,_,hdiv',hy,hc⟩ := h'
  have heq : i+d = j+e := by
    rcases Nat.lt_trichotomy (i+d) (j+e) with h|h|h
    · exact (hc (i+d-j) (by omega) (by rwa [show j+(i+d-j) = i+d by omega])).elim
    · exact h
    · exact (hb (j+e-i) (by omega) (by rwa [show i+(j+e-i) = j+e by omega])).elim
  have ha := congrArg (· % l) heq
  rw [Nat.add_mod,Nat.add_mod j,Nat.mod_eq_zero_of_dvd hdiv,Nat.mod_eq_zero_of_dvd hdiv',add_zero,add_zero,
    Nat.mod_mod,Nat.mod_mod,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at ha
  omega

lemma by_window {x y : Words A n} (h : ∀ a < L, read x (i+a) = read y (j+a)) :
    Good l L i x ↔ Good l L j y := by
  unfold Good
  apply exists_congr
  intro d
  by_cases hd : d < L
  · have he (hh : ∀ a < d, read x (i+a) ≠ 1) : ∀ a < d, read y (j+a) ≠ 1 :=
      fun a ha => (h _ (ha.trans hd)) ▸ hh a ha
    have he' (hh : ∀ a < d, read y (j+a) ≠ 1) : ∀ a < d, read x (i+a) ≠ 1 :=
      fun a ha => (h _ (ha.trans hd)).symm ▸ hh a ha
    rw [h d hd]
    exact and_congr_right (fun _ =>
      and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ⟨he,he'⟩)
  · simp [hd]

lemma occurrence (hl : 0 < l) (x : Words A n) (he : ∀ j < 2*l, read x j ≠ 1)
    (hh : ∃ j < L, read x j = 1) : ∃ i < l, Good l L i x := by
  let d := Nat.find hh
  have hd : d < L ∧ read x d = 1 := Nat.find_spec hh
  have hmin (j : ℕ) (hj : j < d) : read x j ≠ 1 := fun h =>
    Nat.find_min hh hj ⟨hj.trans hd.1,h⟩
  have hd2 : 2*l ≤ d := by by_contra! h; exact he d h hd.2
  have hi := Nat.mod_lt d hl
  refine ⟨d % l,hi,d - d%l,by omega,by omega,?_,?_,?_⟩
  · rw [show d-d%l = l*(d/l) by have := Nat.mod_add_div d l; omega]
    exact dvd_mul_right _ _
  · rw [show d%l+(d-d%l) = d by omega]
    exact hd.2
  · intro j hj
    exact hmin _ (by omega)

end
end EW.Marker
