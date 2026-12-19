import Holant.MachineChart
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# A chart for a simple matrix factor and its commutant

The ambient projector can have smaller rank than the physical edge.
U and V identify its image with a tensor product. This uses no
choice of inner product, involution or preferred system of matrix
units in the residue field.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart
open scoped Kronecker

variable {A B D T k : Type} [Fintype A] [Fintype B] [Fintype D]
variable [DecidableEq A] [DecidableEq B] [CommRing k]

structure Frame (P : Matrix D D k) (F : T → Matrix D D k)
    (U : Matrix D (A × B) k) (V : Matrix (A × B) D k) (W : T → Matrix A A k) : Prop where
  project : U * V = P
  inverse : V * U = 1
  slice : ∀ t, V * F t * U = W t ⊗ₖ (1 : Matrix B B k)

namespace Frame

abbrev Given (D T : Type) := Option T × D × D
abbrev Entry (A B D T : Type) :=
  (D × (A × B)) ⊕ ((A × B) × D) ⊕ (T × A × A)
abbrev Rule (A B D T : Type) :=
  (D × D) ⊕ ((A × B) × (A × B)) ⊕ (T × (A × B) × (A × B))

def data (P : Matrix D D k) (F : T → Matrix D D k) : Given D T → k
  | (none,i,j) => P i j
  | (some t,i,j) => F t i j

def pack (U : Matrix D (A × B) k) (V : Matrix (A × B) D k)
    (W : T → Matrix A A k) : Entry A B D T → k
  | .inl (i,j) => U i j
  | .inr (.inl (i,j)) => V i j
  | .inr (.inr (t,i,j)) => W t i j

def left (v : Entry A B D T → k) : Matrix D (A × B) k :=
  Matrix.of fun i j => v (.inl (i,j))

def right (v : Entry A B D T → k) : Matrix (A × B) D k :=
  Matrix.of fun i j => v (.inr (.inl (i,j)))

def part (v : Entry A B D T → k) (t : T) : Matrix A A k :=
  Matrix.of fun i j => v (.inr (.inr (t,i,j)))

def residual (a : Given D T → k) (v : Entry A B D T → k) : Rule A B D T → k
  | .inl (i,j) => (left v * right v) i j - a (none,i,j)
  | .inr (.inl (i,j)) => (right v * left v) i j - (1 : Matrix (A × B) (A × B) k) i j
  | .inr (.inr (t,i,j)) =>
    (right v * Matrix.of (fun s r => a (some t,s,r)) * left v) i j -
      (part v t ⊗ₖ (1 : Matrix B B k)) i j

def equations (A B D T : Type) [Fintype A] [Fintype B] [Fintype D]
    [DecidableEq A] [DecidableEq B] :
    System (Given D T) (Entry A B D T) (Rule A B D T) where
  run := residual
  map := by
    intro R S _ _ f a v j
    rcases j with ⟨i,j⟩|⟨i,j⟩|⟨t,⟨i,b⟩,j,c⟩ <;>
      simp [residual,Matrix.mul_apply,Matrix.one_apply,
        left,right,part,map_sum,apply_ite f]

theorem realizes {P : Matrix D D k} {F : T → Matrix D D k} {v : Entry A B D T → k} :
    (equations A B D T).Holds (data P F) v ↔ Frame P F (left v) (right v) (part v) := by
  constructor
  · intro h
    constructor
    · exact Matrix.ext (fun i j => sub_eq_zero.mp (h (.inl (i,j))))
    · exact Matrix.ext (fun i j => sub_eq_zero.mp (h (.inr (.inl (i,j)))))
    · exact fun t => Matrix.ext (fun i j => sub_eq_zero.mp (h (.inr (.inr (t,i,j)))))
  · intro h j
    rcases j with ⟨i,j⟩|⟨i,j⟩|⟨t,i,j⟩
    · exact sub_eq_zero.mpr (congrArg (fun M => M i j) h.project)
    · exact sub_eq_zero.mpr (congrArg (fun M => M i j) h.inverse)
    · exact sub_eq_zero.mpr (congrArg (fun M => M i j) (h.slice t))

theorem witness {P : Matrix D D k} {F : T → Matrix D D k} {U : Matrix D (A × B) k}
    {V : Matrix (A × B) D k} {W : T → Matrix A A k} (h : Frame P F U V W) :
    (equations A B D T).Holds (data P F) (pack U V W) :=
  realizes.mpr h

end Frame
end Holant.Oracle.Chart
