import Holant.ClassicalPull
import Holant.ClassicalJoin
import Holant.ClassicalDisplayedGram

/-!
# The physical table theorem

Any catalog of available equality registers defines a classical
family in the sense used for modular support and coefficient recovery.
This includes repeated labels, auxiliary variables, and arbitrary
partitions into the row and column coordinates of a Gram test.
-/

set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed ClassicalSum
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Display

open Conditional Change Assembly

variable {C D σ I J : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  {L : σ → Type} [∀ u, Fintype (L u)]

namespace Catalog

attribute [local instance] tupleSort Family.tupleEq occupiedTuple

variable (W : Catalog S L)

theorem updating [Fintype I] [DecidableEq I] {s : I → σ} (f : Tuple L s → ℂ)
    (x : Tuple L s) (i : I) :
    (∑ y : Tuple L s, (if ∀ j : {u // u ≠ i}, x j = y j then (1 : ℂ) else 0) * f y) =
      ∑ b : L (s i), f (Function.update x i b) := by
  have he (y : Tuple L s) :
      (if ∀ j : {u // u ≠ i}, x j = y j then (1 : ℂ) else 0) * f y =
      ∑ b : L (s i), if Function.update x i b = y then f y else 0 := by
    by_cases h : ∀ j : {u // u ≠ i}, x j = y j
    · have hx : Function.update x i (y i) = y := by
        funext j
        by_cases hj : j = i
        · subst j
          simp
        rw [Function.update_of_ne hj]
        exact h ⟨j,hj⟩
      rw [ite_eq_left h,one_mul,Finset.sum_eq_single_of_mem (ι := L (s i)) (y i) (Finset.mem_univ _),
        ite_eq_left hx]
      intro b _ hb
      exact ite_eq_right (fun h => hb (by simpa using congrFun h i))
    rw [ite_eq_right h,zero_mul]
    symm
    refine Finset.sum_eq_zero fun b _ => ite_eq_right fun hr => h fun j => ?_
    rw [← hr,Function.update_of_ne j.property]
  simp only [he]
  rw [Finset.sum_comm]
  simp

variable [Fintype I] [Fintype J]

omit [Fintype I] in
theorem sum (H : Physical S) [d : DecidableEq I] {s : I → σ} {f : Tuple L s → ℂ}
    (hf : W.Has s f) (i : I) :
    W.Has s (fun x => ∑ a : L (s i), f (Function.update x i a)) := by
  intro fi di
  obtain rfl : d = di := Subsingleton.elim _ _
  let r := fun (j : {u // u ≠ i}) (x y : Tuple L s) => x j = y j
  have h := W.joint H s
  have edges (j : {u // u ≠ i}) : ((W.place s).pair (W.place s)).Allows S
      (Reader.controlled (W.sectors s) (W.sectors s) (fun x y => if r j x y then 1 else 0)) :=
    link H (W.code (s j)) (fun x : Tuple L s => x j) (fun y : Tuple L s => y j)
      (W.watch H s j) (W.watch H s j)
  have hr := all H h h r edges
  have hh := apply_relation H h h _ f hr hf
  refine Eq.mp (congrArg ((W.place s).Allows S) (congrArg (diag (W.sectors s)) ?_)) hh
  funext x
  exact updating f x i

def tables (H : Physical S) : Tables ℂ L where
  has := W.Has
  one s := by intro _ _; exact (W.joint H s).one H
  mul {I} _ {s f g} hf hg := by
    intro _ _
    rw [← diag_mul (W.joint H s).sectors]
    exact Placement.Allows.mul hf hg
  pull s k _ hf := W.pull H s k (@hf)
  sum {I} _ d {s f} hf i := W.sum H (d := d) (@hf) i

theorem split (H : Physical S) [DecidableEq I] [DecidableEq J]
    {s : I → σ} {t : J → σ} {f : Tuple L (Sum.elim s t) → ℂ}
    (h : W.Has (Sum.elim s t) f) :
    ((W.place s).pair (W.place t)).Allows S
      (Reader.controlled (W.sectors s) (W.sectors t)
        (fun x y => f (ClassicalSum.pair x y))) := by
  rw [← prod_diag]
  have hs := W.joint H s
  have ht := W.joint H t
  refine W.assign H (@h) (hs.pair ht) (fun p => ClassicalSum.pair p.1 p.2) ?_
  rintro (i|j)
  · exact keep_left (U := fun x : Tuple L s => W.E (s i) (x i)) H ht (W.watch H s i)
  exact keep_right (U := fun y : Tuple L t => W.E (t j) (y j)) H hs (W.watch H t j)

def ordinary (H : Physical S) : Ordinary L where
  toTables := W.tables H
  conjugate {I} _ {s f} hf := by
    change W.Has s (fun x => star (f x))
    intro _ _
    rw [← diag_adj (W.joint H s).sectors]
    change W.Has s f at hf
    exact Placement.Allows.adjoint hf H.adjoint
  test {I J} _ _ _ _ {s t f} hf :=
    Display.test H (W.joint H s) (W.joint H t) (W.split H (@hf))

def family (H : Physical S) : Family L := (W.ordinary H).family

omit [Fintype I] in
theorem displayed (H : Physical S) {s : I → σ} {f : Tuple L s → ℂ} (hf : W.Has s f) :
    (W.family H).has s f :=
  Interpolation.subset_cone _ (@hf)

end Catalog

end Display

end Holant.Pauli

