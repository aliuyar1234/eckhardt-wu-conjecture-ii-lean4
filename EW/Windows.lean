module

public import EW.Independent

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace EW
noncomputable section

variable {N : Type} [Group N] {A : Type*} [CStarAlgebra A]

lemma slices_equal {I J : Type} [Fintype I] [Fintype J] {p : I → A} {q : J → A}
    (hp : ∑ i, p i = 1) (hq : ∑ j, q j = 1) {S : Finset I} {T : Finset J}
    (h : ∀ i j, p i * q j ≠ 0 → (i ∈ S ↔ j ∈ T)) :
    ∑ i ∈ S, p i = ∑ j ∈ T, q j := by
  classical
  have he (i : I) (hi : i ∈ S) : ∑ j ∈ T, p i * q j = p i := by
    calc
      _ = ∑ j, p i * q j := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hj
        by_contra hn
        exact hj ((h i j hn).mp hi)
      _ = _ := by rw [← Finset.mul_sum,hq,mul_one]
  have he' (j : J) (hj : j ∈ T) : ∑ i ∈ S, p i * q j = q j := by
    calc
      _ = ∑ i, p i * q j := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi
        by_contra hn
        exact hi ((h i j hn).mpr hj)
      _ = _ := by rw [← Finset.sum_mul,hp,one_mul]
  calc
    _ = ∑ i ∈ S, ∑ j ∈ T, p i * q j := (Finset.sum_congr rfl he).symm
    _ = _ := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl he'

lemma eigen_eq {x y t : A} {a b : ℤˣ} (hx : x*t = signC a • x) (hy : t*y = signC b • y)
    (h : x*y ≠ 0) : a = b := by
  by_contra hn
  have he := mul_assoc x t y
  rw [hx,hy,smul_mul_assoc,mul_smul_comm] at he
  exact h ((smul_eq_zero.mp (show (signC a-signC b) • (x*y) = 0 by rw [sub_smul,he,sub_self])).resolve_left (sub_ne_zero.mpr (signC_sep hn)))

namespace Marker
variable {X : Type} [CommGroup X] [Fintype X] (d : Signs X)
    {n : ℕ} (f : Words X n →* A)

abbrev piece (l L i : ℕ) := (d.pi (Fin n)).region f (event X n l L i)

lemma detect (β : Aut A) {x y : Words X n} {i j : Fin n}
    (h : ∀ a : X, β (f (Pi.mulSingle i a)) = f (Pi.mulSingle j a))
    (hne : β ((d.pi (Fin n)).atom f x) * (d.pi (Fin n)).atom f y ≠ 0) :
    x i = y j := by
  apply d.separates
  intro a
  have hx := congrArg β ((d.pi (Fin n)).eigen' f x (Pi.mulSingle i a))
  have hy := (d.pi (Fin n)).eigen f y (Pi.mulSingle j a)
  rw [map_mul,h,map_smul,d.pi_single] at hx
  rw [d.pi_single] at hy
  exact eigen_eq hx hy hne

lemma window_map (β : Aut A) {l L i j : ℕ}
    (hi : i+L ≤ n) (hj : j+L ≤ n)
    (h : ∀ (a : ℕ) (ha : a < L) (b : X),
      β (f (Pi.mulSingle (⟨i+a,by omega⟩ : Fin n) b)) =
        f (Pi.mulSingle (⟨j+a,by omega⟩ : Fin n) b)) :
    β (piece d f l L i) = piece d f l L j := by
  unfold piece Signs.region
  rw [map_sum]
  have hh : (∑ x, β ((d.pi (Fin n)).atom f x)) = 1 := by rw [← map_sum,Signs.atom_sum,map_one]
  apply slices_equal hh (Signs.atom_sum _ _)
  intro x y he
  rw [mem_event,mem_event]
  apply by_window
  intro a ha
  rw [read_lt x (show i+a<n by omega),read_lt y (show j+a<n by omega)]
  exact detect d f β (h a ha) he

lemma pieces_orth (hf : ∀ y, f y ∈ unitary A) {l L : ℕ} :
    Orth (fun i : Fin l => piece d f l L i.val) := by
  refine ⟨fun i => (d.pi (Fin n)).region_proj f hf _,?_⟩
  intro i j h
  have hd := event_disjoint X n L i.isLt j.isLt (fun he => h (Fin.ext he))
  exact ((d.pi (Fin n)).atom_orth f hf).sum_disjoint
    (fun a ha b hb he => Finset.disjoint_left.mp hd ha (he.symm ▸ hb))

end Marker
end
end EW
