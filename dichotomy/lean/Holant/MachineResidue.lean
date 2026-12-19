import Holant.MachineModulo
import Holant.MachineStructure

/-! A dense unary presentation of the entire residue algebra. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Modular
open Integral

variable {D X : Type} [DecidableEq D] {F : Alphabet D} (T : Model F)
variable (p : X → ℕ) [∀ x, Fact (p x).Prime]

def algebra : Index (fun x => T.Residue (p x)) :=
  ((Index.modulo p).power T.poly.natDegree).rename (fun x => (coords T (p x)).toEquiv)

variable {p} {ε : Bool} {ok : Answer → Prop} {enc : X → Word}

theorem algebra_item (h : Unary ε ok enc p) (v : ∀ x, T.Residue (p x)) :
    (algebra T p).Item ε ok enc v ↔
      ∀ i : T.Index, (Index.modulo p).Item ε ok enc (fun x => coords T (p x) (v x) i) :=
  Index.power_item (Index.modulo_ops h).clock (fun x => coords T (p x) (v x))

theorem algebra_fixed (h : Unary ε ok enc p) (a : AdjoinRoot T.poly) :
    (algebra T p).Item ε ok enc (fun x => reduce T (p x) a) := by
  apply (algebra_item T h _).mpr
  exact fun i => ((Index.modulo_ops h).integer (T.basis.repr a i)).cong
    (fun _ => (fixed_coord T _ _).symm)

theorem algebra_ops (h : Unary ε ok enc p) : (algebra T p).RingOps ε ok enc where
  clock := h.pow _
  zero := (algebra_fixed T h 0).cong (fun _ => map_zero _)
  one := (algebra_fixed T h 1).cong (fun _ => map_one _)
  plus := by
    intro Y code a v w ha hv hw
    have k := h.read a ha
    have r := Index.modulo_ops k
    apply (algebra_item T k _).mpr
    intro i
    apply (r.add ((algebra_item T k v).mp hv i) ((algebra_item T k w).mp hw i)).cong
    intro y
    rw [map_add,Pi.add_apply]
  times := by
    intro Y code a v w ha hv hw
    have k := h.read a ha
    have r := Index.modulo_ops k
    apply (algebra_item T k _).mpr
    intro t
    have left := (algebra_item T k v).mp hv
    have right := (algebra_item T k w).mp hw
    apply (r.sum_fixed (g := fun y i => ∑ j : T.Index,
      coords T (p (a y)) (v y) i * (coords T (p (a y)) (w y) j *
        (T.basis.repr (T.basis i * T.basis j) t : ZMod (p (a y))))) ?_).cong
    · exact fun _ => (multiply T _ _ _).symm
    · intro i
      apply r.sum_fixed
      exact fun j => r.mul (left i) (r.mul (right j)
        (r.integer (T.basis.repr (T.basis i * T.basis j) t)))

end Holant.Oracle.Modular
