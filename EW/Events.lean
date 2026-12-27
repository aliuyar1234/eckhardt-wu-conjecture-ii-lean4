module

public import EW.MarkerCounts
public import EW.Cycles

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW.Marker
noncomputable section
open scoped Classical
open Function Finset

variable {A : Type} [One A] [Fintype A] {n l L i j : ℕ}

lemma rot_pow (j : Fin n) (i : ℕ) (h : i+j.val < n) :
    ((finRotate n ^ i) j).val = i + j.val := by
  induction i with
  | zero => rw [pow_zero,Equiv.Perm.one_apply,zero_add]
  | succ i ih =>
    rw [pow_succ',Equiv.Perm.mul_apply]
    have hi := ih (by omega)
    rcases rotate_cases ((finRotate n ^ i) j) with hh|⟨_,hh⟩ <;> omega

def slide (A : Type) (n i : ℕ) : Equiv.Perm (Words A n) :=
  (finRotate n ^ i).arrowCongr (Equiv.refl A)

omit [Fintype A] in
lemma slide_read (x : Words A n) (h : i+j < n) :
    read (slide A n i x) (i+j) = read x j := by
  rw [read_lt _ h,read_lt _ (by omega : j<n)]
  let a : Fin n := ⟨j,by omega⟩
  have he : (finRotate n ^ i) a = ⟨i+j,h⟩ := Fin.ext (rot_pow a i h)
  rw [← he]
  change x ((finRotate n ^ i).symm ((finRotate n ^ i) a)) = x a
  rw [Equiv.symm_apply_apply]

def event (A : Type) [One A] [Fintype A] (n l L i : ℕ) : Finset (Words A n) :=
  univ.filter (Good l L i)

lemma mem_event {x : Words A n} : x ∈ event A n l L i ↔ Good l L i x := by simp [event]

lemma event_disjoint (A : Type) [One A] [Fintype A] (n L : ℕ) {i j l : ℕ}
    (hi : i < l) (hj : j < l) (hne : i ≠ j) :
    Disjoint (event A n l L i) (event A n l L j) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  rcases Nat.lt_or_gt_of_ne hne with h|h
  · exact incompatible hi hj h (mem_event.mp hx) (mem_event.mp hy)
  · exact incompatible hj hi h (mem_event.mp hy) (mem_event.mp hx)

lemma event_card (A : Type) [One A] [Fintype A] (l : ℕ) (hi : i + L ≤ n) :
    (event A n l L i).card = (event A n l L 0).card := by
  symm
  let e := slide A n i
  have h (x : Words A n) : x ∈ event A n l L 0 ↔ e x ∈ event A n l L i := by
    rw [mem_event,mem_event]
    apply by_window
    intro a ha
    rw [zero_add,show e = slide A n i from rfl,slide_read _ (by omega)]
  apply card_nbij' e e.symm
  · exact fun x hx => (h x).mp hx
  · intro y hy
    exact (h (e.symm y)).mpr (by rwa [e.apply_symm_apply])
  · exact fun _ _ => e.symm_apply_apply _
  · exact fun _ _ => e.apply_symm_apply _

variable [DecidableEq A]

def levels (A : Type) [One A] [Fintype A] [DecidableEq A] (n l L : ℕ) (t : Finset ℕ) :
    Finset (Words A n) := t.biUnion (event A n l L)

omit [DecidableEq A] in
lemma disjoint_events (A : Type) [One A] [Fintype A] (n L : ℕ)
    {t : Finset ℕ} (ht : ∀ i ∈ t, i < l) :
    (t : Set ℕ).PairwiseDisjoint (event A n l L) :=
  fun i hi j hj hij => event_disjoint _ _ _ (ht i hi) (ht j hj) hij

lemma levels_card (A : Type) [One A] [Fintype A] [DecidableEq A] (hn : l+L ≤ n)
    {t : Finset ℕ} (ht : ∀ i ∈ t, i < l) :
    (levels A n l L t).card = t.card * (event A n l L 0).card := by
  rw [levels,card_biUnion (disjoint_events _ _ _ ht)]
  exact sum_const_nat (fun i hi => event_card A l (by have := ht i hi; omega))

lemma missed (hl : 0 < l) :
    (levels A n l L (range l))ᶜ ⊆ marked A n (2*l) ∪ (marked A n L)ᶜ := by
  intro x hx
  rw [mem_union,mem_compl,marked_iff,marked_iff]
  apply Classical.byContradiction
  intro he
  push Not at he
  obtain ⟨i,hi,h⟩ := occurrence hl x he.1 he.2
  exact mem_compl.mp hx (mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_event.mpr h⟩)

end
end EW.Marker
