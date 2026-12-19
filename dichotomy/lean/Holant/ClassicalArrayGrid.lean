import Holant.ClassicalGrid

/-!
# Product of the incidence grids of a vertex

The slot set at a vertex is a dependent sum over the incidences.
All local label tuples give one grid on the full physical array.
Its exchange for an arbitrary subset is a product of the separate
incidence exchanges, in the same order as the original ket.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Slot

namespace Array

open Change Conditional Assembly

variable {H : Type} [Fintype H] [DecidableEq H]
  {B J : H → Type} [∀ t, Fintype (B t)] [∀ t, Fintype (J t)]
  {E : ∀ t, J t → Op (B t)} (L : ∀ t, Grid (E t))

abbrev Positions := Σ t, (L t).I
abbrev Row (a : Config J) (i : Positions L) := (L i.1).T (a i.1) i.2
abbrev Grouped (a : Config J) (t : H) := Config ((L t).T (a t))

def group (a : Config J) : Config (Row L a) ≃ Config (Grouped L a) where
  toFun x t i := x ⟨t,i⟩
  invFun y i := y i.1 i.2
  left_inv _ := rfl
  right_inv _ := rfl

def chart (a : Config J) : Matrix (Config B) (Config (Row L a)) ℂ :=
  (kron (X := B) (Y := Grouped L a) (fun t => (L t).V (a t))).submatrix id (group L a)

def grid : Grid (family E) where
  I := Positions L
  T := Row L
  V := chart L
  iso a := by
    rw [chart,Matrix.conjTranspose_submatrix,← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
      kron_iso _ (fun t => (L t).iso (a t)),Matrix.submatrix_one_equiv]
  supp a := by
    rw [chart,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_id_id,
      kron_star,kron_mul,family]
    exact congrArg kron (funext fun t => (L t).supp (a t))

def subset (s : Finset (Positions L)) (t : H) : Finset (L t).I :=
  Finset.univ.filter fun i => (⟨t,i⟩ : Positions L) ∈ s

def bundle (a : Config J) := ((group L a).prodCongr (group L a)).trans
  (Assembly.zip (Grouped L a) (Grouped L a))

omit [∀ t, Fintype (J t)] [DecidableEq H] in
theorem cover (a : Config J) :
    chart L a ⊗ₖ chart L a = (kron (X := fun t => B t × B t)
      (Y := fun t => Grouped L a t × Grouped L a t)
      (fun t => (L t).V (a t) ⊗ₖ (L t).V (a t))).submatrix
      (Assembly.zip B B) (bundle L a) := by
  ext ⟨x,y⟩ ⟨u,v⟩
  simp only [chart,Matrix.kronecker_apply,Matrix.submatrix_apply,kron,Matrix.of_apply,
    ← Finset.prod_mul_distrib]
  rfl

omit [∀ t, Fintype (J t)] in
theorem swap_cover (a : Config J) (s : Finset (Positions L)) :
    flipGate (Slot.swap (Row L a) s) =
      (kron (X := fun t => Grouped L a t × Grouped L a t)
        (Y := fun t => Grouped L a t × Grouped L a t)
        (fun t => flipGate (Slot.swap ((L t).T (a t)) (subset L s t)))).submatrix
        (bundle L a) (bundle L a) := by
  have h (x : Config (Row L a) × Config (Row L a)) (t : H) :
      Slot.swap ((L t).T (a t)) (subset L s t) (bundle L a x t) =
        bundle L a (Slot.swap (Row L a) s x) t := by
    refine Prod.ext ?_ ?_ <;> funext i <;>
      simp [Slot.swap,subset,bundle,group,Assembly.zip,Prod.map]
  ext x y
  simp only [flipGate,Matrix.of_apply,Matrix.submatrix_apply,kron,h]
  split
  next he => rw [he]; symm; exact Finset.prod_eq_one fun _ _ => ite_eq_left rfl
  next he =>
    obtain ⟨t,ht⟩ := Function.ne_iff.mp ((bundle L a).injective.ne he)
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ t) (ite_eq_right ht)

omit [∀ t, Fintype (J t)] in
theorem exchange_cover (a : Config J) (s : Finset (Positions L)) :
    exchange (chart L a) s =
      (kron (X := fun t => B t × B t) (Y := fun t => B t × B t)
        (fun t => exchange ((L t).V (a t)) (subset L s t))).submatrix
        (Assembly.zip B B) (Assembly.zip B B) := by
  rw [exchange,cover,swap_cover,Channel.expand,Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,kron_star,kron_mul,kron_mul]
  rfl

theorem operator (s : Finset (Positions L)) :
    (grid L).gate s =
      (kron (X := fun t => B t × B t) (Y := fun t => B t × B t)
        (fun t => (L t).gate (subset L s t))).submatrix
        (Assembly.zip B B) (Assembly.zip B B) := by
  change ∑ a, exchange (chart L a) s = _
  ext x y
  simp only [Matrix.sum_apply,exchange_cover,Matrix.submatrix_apply,kron,Matrix.of_apply,
    Grid.gate,Fintype.prod_sum]

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} {P : ∀ t, Placement C D (B t)}
  [∀ t, DecidableEq (B t)] [∀ t, Nonempty (B t)]

theorem available (H' : Physical S)
    (h : ∀ t s, ((P t).pair (P t)).Allows S ((L t).gate s))
    (s : Finset (Positions L)) :
    ((arena P).pair (arena P)).Allows S ((grid L).gate s) := by
  rw [operator]
  exact (arena_pair P P).move
    (kron_gate (P := fun t => (P t).pair (P t)) H' _ (fun t => h t (subset L s t)))

end Array

end Slot

end Holant.Pauli

