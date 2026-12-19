import Holant.ClassicalArrayGrid

/-!
# Locating an individual slot in the original vertex

Before an exchange the slot can be viewed either as one member of
the flattened slot set or as a factor of one physical incidence.
The two views give the same matrix on the ambient configuration.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Pauli

open Matrix Channel
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Slot

namespace Array

open Change

variable {H : Type} [Fintype H] [DecidableEq H]
  {B J : H → Type} [∀ t, Fintype (B t)] [∀ t, Nonempty (B t)] [∀ t, DecidableEq (B t)]
  {E : ∀ t, J t → Op (B t)} (L : ∀ t, Grid (E t)) (a : Config J)
  (t : H) (i : (L t).I)

def divide := (group L a).trans (readOne (Grouped L a) t)

omit [∀ t, DecidableEq (B t)] [∀ t, Nonempty (B t)] in
theorem away (x y : Config (Row L a)) :
    (separate (Row L a) ⟨t,i⟩ x).2 = (separate (Row L a) ⟨t,i⟩ y).2 ↔
      (separate ((L t).T (a t)) i (divide L a t x).1).2 =
        (separate ((L t).T (a t)) i (divide L a t y).1).2 ∧
      (divide L a t x).2 = (divide L a t y).2 := by
  change (Bundle.view (Row L a) ({(⟨t,i⟩ : Positions L)}ᶜ)).read x =
      (Bundle.view (Row L a) ({(⟨t,i⟩ : Positions L)}ᶜ)).read y ↔
    (Bundle.view ((L t).T (a t)) ({i}ᶜ)).read (group L a x t) =
      (Bundle.view ((L t).T (a t)) ({i}ᶜ)).read (group L a y t) ∧
    (Bundle.view (Grouped L a) ({t}ᶜ)).read (group L a x) =
      (Bundle.view (Grouped L a) ({t}ᶜ)).read (group L a y)
  simp only [Bundle.eq,Finset.mem_compl,Finset.mem_singleton]
  constructor
  · intro h
    constructor
    · intro j hj
      exact h ⟨t,j⟩ (by simpa using hj)
    intro u hu
    funext j
    exact h ⟨u,j⟩ (fun he => hu (congrArg Sigma.fst he))
  rintro ⟨h,k⟩ ⟨u,j⟩ hn
  by_cases hu : u = t
  · subst u
    exact h j (by simpa using hn)
  exact congrFun (k u hu) j

def inside {I : Type} [Fintype I] [DecidableEq I] {T : I → Type}
    [∀ i, Nonempty (T i)] [∀ i, DecidableEq (T i)] (i : I) (D : Op (T i)) :
    Op (Config T) :=
  (D ⊗ₖ (1 : Op (rest T i))).submatrix (separate T i) (separate T i)

omit [∀ t, DecidableEq (B t)] [∀ t, Nonempty (B t)] in
theorem compare (D : Op ((L t).T (a t) i)) :
    inside (T := Row L a) ⟨t,i⟩ D =
    ((inside (T := (L t).T (a t)) i D) ⊗ₖ (1 : Op (rest (Grouped L a) t))).submatrix
      (divide L a t) (divide L a t) := by
  ext x y
  have entry {A B : Type} (M : Op A) (N : Op B) (p q : A × B) :
      (M ⊗ₖ N) p q = M p.1 q.1 * N p.2 q.2 := rfl
  simp only [inside,Matrix.submatrix_apply,entry,Matrix.one_apply]
  rw [mul_assoc]
  exact congrArg (D (x ⟨t,i⟩) (y ⟨t,i⟩) * ·)
    ((if_congr (away L a t i x y) rfl rfl).trans (by simp [ite_and]; split_ifs <;> rfl))

omit [∀ t, DecidableEq (B t)] in
theorem divide_chart :
    chart L a = (((L t).V (a t)) ⊗ₖ
      restMap (X := B) (Y := Grouped L a) (fun u => (L u).V (a u)) t).submatrix
      (readOne B t) (divide L a t) := by
  ext x y
  exact split_entry (X := B) (Y := Grouped L a) (fun u => (L u).V (a u)) t x (group L a y)

omit [∀ t, Fintype (B t)] [∀ t, DecidableEq (B t)] [∀ t, Nonempty (B t)] in
theorem inside_lift {I X : Type} [Fintype I] [DecidableEq I] {T : I → Type}
    [∀ i, Nonempty (T i)] [∀ i, DecidableEq (T i)] [∀ i, Fintype (T i)]
    (V : Matrix X (Config T) ℂ) (i : I) (D : Op (T i)) :
    action (Slot.chart V i) D = expand V (inside i D) := by
  rw [action_apply,Slot.chart,inside,expand,expand]
  have he : D ⊗ₖ (1 : Op (rest T i)) =
      ((D ⊗ₖ (1 : Op (rest T i))).submatrix (separate T i) (separate T i)).submatrix
        (separate T i).symm (separate T i).symm := by
    rw [Matrix.submatrix_submatrix,Equiv.self_comp_symm,Matrix.submatrix_id_id]
  have h (P : Op (Config T)) : V.submatrix id (separate T i).symm *
      P.submatrix (separate T i).symm (separate T i).symm *
      (V.submatrix id (separate T i).symm)ᴴ = V * P * Vᴴ := by
    rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,
      Matrix.submatrix_id_id]
  exact (congrArg (fun R => V.submatrix id (separate T i).symm * R *
    (V.submatrix id (separate T i).symm)ᴴ) he).trans (h _)

def otherMap := restMap (X := B) (Y := Grouped L a) (fun u => (L u).V (a u)) t

omit [∀ t, DecidableEq (B t)] in
theorem split_element (D : Op ((L t).T (a t) i)) :
    action (Slot.chart (chart L a) (⟨t,i⟩ : Positions L)) D =
      (action (Slot.chart ((L t).V (a t)) i) D ⊗ₖ
       (otherMap L a t * (otherMap L a t)ᴴ)).submatrix (readOne B t) (readOne B t) := by
  erw [inside_lift (chart L a) (⟨t,i⟩ : Positions L) D,inside_lift ((L t).V (a t)) i D,
    divide_chart L a t,compare L a t i D,expand,Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]
  change (expand ((L t).V (a t) ⊗ₖ otherMap L a t) _).submatrix _ _ = _
  rw [expand_pair]
  have he : expand (otherMap L a t) 1 = otherMap L a t * (otherMap L a t)ᴴ :=
    by rw [expand,Matrix.mul_one]
  rw [he]

omit [∀ t, DecidableEq (B t)] [∀ t, Nonempty (B t)] in
theorem other_iso : (otherMap L a t)ᴴ * otherMap L a t = 1 :=
  rest_iso (X := B) (Y := Grouped L a) _ (fun u => (L u).iso (a u)) t

end Array

end Slot

end Holant.Pauli

