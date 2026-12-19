import Holant.MachineWeylTest

/-!
# The system for simultaneous character and frame selection

Every equation commutes with ring maps. This gives a uniform field
degree and a compiler for the two coordinate changes and all character
values without choosing a preferred primitive root.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart.Weyl
open Matrix Quadratic

variable {D I k G B : Type} [Fintype I] [Fintype D] [Fintype G] [Fintype B]
  [AddCommGroup G] [AddCommGroup B] [DecidableEq G] [DecidableEq D]

abbrev Given (D I : Type) := I × (D × D) × (D × D)
abbrev Entry (D G B : Type) := (D × G) ⊕ (G × D) ⊕ (B × G)
abbrev Rule (D I G B : Type) :=
  Identity G B ⊕ (D × D) ⊕ (G × G) ⊕ (G × B × (I → D × D))

def data (Q : I → Matrix (D × D) (D × D) k) : Given D I → k :=
  fun p => Q p.1 p.2.1 p.2.2

def pack (U : Matrix D G k) (V : Matrix G D k) (v : B → G → k) : Entry D G B → k
  | .inl (d,g) => U d g
  | .inr (.inl (g,d)) => V g d
  | .inr (.inr (b,x)) => v b x

def cut (a : Given D I → k) (i : I) := Matrix.of fun x y => a (i,x,y)
def left (w : Entry D G B → k) := Matrix.of fun d g => w (.inl (d,g))
def right (w : Entry D G B → k) := Matrix.of fun g d => w (.inr (.inl (g,d)))
def table (w : Entry D G B → k) (b : B) (x : G) := w (.inr (.inr (b,x)))

def residual [CommRing k] (a : Given D I → k) (w : Entry D G B → k) : Rule D I G B → k
  | .inl j => check (table w) j
  | .inr (.inl (i,j)) => (left w * right w) i j - (1 : Matrix D D k) i j
  | .inr (.inr (.inl (i,j))) => (right w * left w) i j - (1 : Matrix G G k) i j
  | .inr (.inr (.inr (x,b,t))) => test (cut a) (left w) (right w) (table w) x b t

def equations (D I G B : Type) [Fintype I] [Fintype D] [Fintype G] [Fintype B]
    [AddCommGroup G] [AddCommGroup B] [DecidableEq G] [DecidableEq D] :
    System (Given D I) (Entry D G B) (Rule D I G B) where
  run := residual
  map := by
    intro R S _ _ f a w j
    rcases j with j|⟨i,j⟩|⟨i,j⟩|⟨x,b,t⟩
    · exact check_map f (table w) j
    · simp [residual,left,right,Matrix.mul_apply,Matrix.one_apply,apply_ite f]
    · simp [residual,left,right,Matrix.mul_apply,Matrix.one_apply,apply_ite f]
    · simp only [residual,test,map_prod,delta_map]
      rfl

variable [Field k] {Q : I → Matrix (D × D) (D × D) k}
  {U : Matrix D G k} {V : Matrix G D k} {P : Characters G B k}

theorem witness (h : Coordinates Q U V P) :
    (equations D I G B).Holds (data Q) (pack U V P.val) := by
  rintro (j|⟨i,j⟩|⟨i,j⟩|⟨x,b,t⟩)
  · exact checked P j
  · exact sub_eq_zero.mpr (congrArg (fun M => M i j) h.forward)
  · exact sub_eq_zero.mpr (congrArg (fun M => M i j) h.inverse)
  · exact (succeeds (Q := Q) (U := U) (V := V) (v := P.val) (a := x) (b := b)).mpr
      (h.line x b) t

theorem obtain_chart {w : Entry D G B → k} (hb : (Fintype.card B : k) ≠ 0)
    (h : (equations D I G B).Holds (data Q) w) :
    ∃ P : Characters G B k, P.val = table w ∧ Coordinates Q (left w) (right w) P := by
  let R := chars (table w) hb (fun j => h (.inl j))
  exact ⟨R,rfl,
    Matrix.ext (fun i j => sub_eq_zero.mp (h (.inr (.inl (i,j))))),
    Matrix.ext (fun i j => sub_eq_zero.mp (h (.inr (.inr (.inl (i,j)))))),
    fun x b => (succeeds (Q := Q) (U := left w) (V := right w) (v := table w)
      (a := x) (b := b)).mp (fun t => h (.inr (.inr (.inr (x,b,t)))))⟩

end Holant.Oracle.Chart.Weyl
