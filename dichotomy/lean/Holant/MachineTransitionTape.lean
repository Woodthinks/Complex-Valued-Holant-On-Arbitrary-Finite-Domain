import Holant.MachineTransition
import Holant.MachineMatrix
import Holant.MachineNumbering

/-!
# Finite storage for transfer maps

The ambient dimension is fixed. A matrix-space map is flattened by
the explicit product of its two row indices and its two column indices.
These records name actual matrices, without quotienting by random
evaluations.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle
open Encoding ClassicalSum.Cycle

namespace Tape

theorem pair_inj {A B : Type} {a : A → Word} {b : B → Word}
    (ha : Function.Injective a) (hb : Function.Injective b) : Function.Injective (pair a b) := by
  intro u v h
  obtain ⟨p,q⟩ := push_eq.mp h
  exact Prod.ext (ha p) (hb q)

theorem section_inj {A : Type} {a : A → Word} {n : ℕ}
    (h : Function.Injective a) : Function.Injective (sectionCode a (n := n)) := by
  intro x y e
  have p := pack_injective (push_eq.mp e).2
  rw [List.map_ofFn,List.map_ofFn] at p
  exact funext fun i => h (congrFun (List.ofFn_injective p) i)

theorem matrix_inj {A : Type} {a : A → Word} {n m : ℕ}
    (h : Function.Injective a) : Function.Injective (matrixCode a (m := m) (n := n)) := by
  intro x y e
  ext i j
  have u : (fun i j => x i j) = (fun i j => y i j) := section_inj (section_inj h) e
  exact congrFun (congrFun u i) j

end Tape

namespace Transfer
variable {A : Type} {d b : ℕ}

abbrev Box (d : ℕ) (K : Type) := MapOn (Fin d) K
abbrev Key (b d : ℕ) (K : Type) := Fin b × Fin b × Box d K

def flat (T : Box d A) : Matrix (Fin (d*d)) (Fin (d*d)) A :=
  T.submatrix finProdFinEquiv.symm finProdFinEquiv.symm

theorem flat_inj : Function.Injective (flat (d := d) (A := A)) := by
  intro T U e
  ext x y
  simpa [flat] using congrArg (fun M => M (finProdFinEquiv x) (finProdFinEquiv y)) e

theorem flat_mul [Field A] (T U : Box d A) : flat (T * U) = flat T * flat U := by
  ext i j
  simp only [flat,Matrix.submatrix_apply,Matrix.mul_apply]
  exact Fintype.sum_equiv finProdFinEquiv _ _ (fun x => by simp)

def boxCode (a : A → Word) (T : Box d A) := Tape.matrixCode a (flat T)
abbrev keyCode (a : A → Word) : Key b d A → Word :=
  Tape.pair Tape.number (Tape.pair Tape.number (boxCode a))

theorem box_inj {a : A → Word} (h : Function.Injective a) :
    Function.Injective (boxCode (d := d) a) :=
  (Tape.matrix_inj h).comp flat_inj

theorem key_inj {a : A → Word} (h : Function.Injective a) :
    Function.Injective (keyCode (d := d) (b := b) a) :=
  Tape.pair_inj Tape.number_unique (Tape.pair_inj Tape.number_unique (box_inj h))

def keySize (b d k : ℕ) :=
  fieldSize b (fieldSize b (recordsSize (d*d) (recordsSize (d*d) k)))

theorem bound (a : A → Word) {k : ℕ} (h : ∀ v, (a v).length ≤ k) (t : Key b d A) :
    (keyCode a t).length ≤ keySize b d k := by
  have g := Tape.matrix_bound a (flat t.2.2) h
  simp only [keyCode,Tape.pair,boxCode,push_length,Tape.number,unary,
    List.length_replicate,keySize,fieldSize]
  omega

end Transfer
end Holant.Oracle
