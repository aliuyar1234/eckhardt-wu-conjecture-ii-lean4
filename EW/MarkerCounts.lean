module

public import EW.Markers

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW.Marker
noncomputable section
open scoped Classical
open Function Finset

variable {A : Type} [One A] [Fintype A] {n l L i j : ℕ}

def marked (A : Type) [One A] [Fintype A] (n r : ℕ) : Finset (Words A n) :=
  univ.filter (fun x => ∃ j < r, read x j = 1)

lemma marked_iff {r : ℕ} {x : Words A n} : x ∈ marked A n r ↔ ∃ j < r, read x j = 1 := by
  simp [marked]

lemma count_marked (A : Type) [One A] [Fintype A] {r : ℕ} (hr : r ≤ n) :
    (marked A n r).card * Fintype.card A ≤ r * Fintype.card (Words A n) := by
  have hh (x : marked A n r) : ∃ j : Fin r, x.val (Fin.castLE hr j) = 1 := by
    obtain ⟨j,hj,h⟩ := marked_iff.mp x.property
    rw [read_lt x.val (hj.trans_le hr)] at h
    exact ⟨⟨j,hj⟩,h⟩
  choose v hv using hh
  let f : (marked A n r) × A → Fin r × Words A n := fun p =>
    (v p.1, update p.1.val (Fin.castLE hr (v p.1)) p.2)
  let g : Fin r × Words A n → Words A n × A := fun p =>
    (update p.2 (Fin.castLE hr p.1) 1,p.2 (Fin.castLE hr p.1))
  have hg (x : (marked A n r) × A) : g (f x) = (x.1.val,x.2) := by
    simp only [f,g,update_idem,update_self]
    have h := update_eq_self (Fin.castLE hr (v x.1)) x.1.val
    rw [hv] at h
    rw [h]
  have hi : Injective f := by
    intro x y he
    have hh := congrArg g he
    rw [hg,hg] at hh
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hh)) (congrArg (@Prod.snd (Words A n) A) hh)
  simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin] using
    Fintype.card_le_of_injective f hi

lemma count_unmarked (A : Type) [One A] [Fintype A] [DecidableEq A] {r : ℕ} (hr : r ≤ n) :
    (marked A n r)ᶜ.card * r ≤ Fintype.card (Words A n) * Fintype.card A := by
  let U := (marked A n r)ᶜ
  have hno (x : U) (i : Fin r) : x.val (Fin.castLE hr i) ≠ 1 := by
    intro he
    exact mem_compl.mp x.property (marked_iff.mpr ⟨i.val,i.isLt,
      by rw [read_lt _ (i.isLt.trans_le hr)]; exact he⟩)
  let f : U × Fin r → Words A n × A := fun p =>
    (update p.1.val (Fin.castLE hr p.2) 1,p.1.val (Fin.castLE hr p.2))
  have hi : Injective f := by
    rintro ⟨x,i⟩ ⟨y,j⟩ he
    have hh : update x.val (Fin.castLE hr i) 1 = update y.val (Fin.castLE hr j) 1 :=
      congrArg Prod.fst he
    have hij : i = j := by
      by_contra hn
      have hne : Fin.castLE hr i ≠ Fin.castLE hr j := fun h =>
        hn (Fin.ext (congrArg (@Fin.val n) h))
      have h := congrFun hh (Fin.castLE hr i)
      rw [update_self,update_of_ne hne] at h
      exact hno y i h.symm
    subst j
    have h' : x.val (Fin.castLE hr i) = y.val (Fin.castLE hr i) := congrArg Prod.snd he
    have hw := congrArg (fun z => update z (Fin.castLE hr i) (x.val (Fin.castLE hr i))) hh
    simp only [update_idem] at hw
    rw [update_eq_self,h',update_eq_self] at hw
    exact Prod.ext (Subtype.ext hw) rfl
  simpa only [U,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin] using
    Fintype.card_le_of_injective f hi

lemma bound_bad {l L m a b d : ℕ} (hm : 4*l*(l+1) ≤ m) (hm' : 0 < m)
    (hL : 2*m*(l+1) ≤ L) (ha : a*m ≤ 2*l*d) (hb : b*L ≤ d*m) :
    (l+1)*(a+b) ≤ d := by
  have ha' : 2*(l+1)*a ≤ d := by
    apply Nat.le_of_mul_le_mul_right _ hm'
    calc
      _ = 2*(l+1)*(a*m) := by ring
      _ ≤ 2*(l+1)*(2*l*d) := Nat.mul_le_mul_left _ ha
      _ = d*(4*l*(l+1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left d hm
  have hb' : 2*(l+1)*b ≤ d := by
    apply Nat.le_of_mul_le_mul_right _ hm'
    calc
      _ = b*(2*m*(l+1)) := by ring
      _ ≤ b*L := Nat.mul_le_mul_left b hL
      _ ≤ _ := hb
  nlinarith

end
end EW.Marker
