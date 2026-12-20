import Compatibility.LinearProgramming.Simulate
import Compatibility.LinearProgramming.Bytes
import CountingLP.Holant.Proofs.Traversal.RationalLP.Codec
import CountingLP.Holant.Complexity.RationalArithmetic.ScalarMachines

/-! The linear programming interface uses the same bounded systems and
the same bit encodings as the upstream machines. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Compatibility
open Oracle Oracle.LP LocalDrafts.TraversalCompletion.RationalLP

def convert (d : LP.System) := Codec.pack d.rows d.cols d.coeff d.rhs

theorem feasible (d : LP.System) (x : Fin d.cols → ℚ) :
    Codec.Feasible (convert d).val x ↔ d.Feasible x :=
  Codec.pack_feasible d.rows d.cols d.coeff d.rhs x

theorem active (d : LP.System) (j : Fin d.cols) :
    Codec.Positive (convert d).val j ↔ d.Active j := by
  exact exists_congr fun x => and_congr_left' (feasible d x)

theorem integer_bytes (z : ℤ) : Complexity.IntegerArithmetic.encoding.encode z = integer z :=
  bits _

theorem input_bytes (d : LP.System) : Codec.inputEncoding.encode (convert d) = d.input := by
  change Codec.wireEncoding.encode
    (d.rows,d.cols,List.ofFn (fun i => List.ofFn (d.coeff i)),List.ofFn d.rhs) = _
  simp only [Codec.wireEncoding,Codec.rowsEncoding,Codec.rowEncoding,pair,framedVec,integer_bytes]
  rfl

theorem out_list (d : LP.System) (xs : List ℚ) (h : xs.length = d.cols) :
    List.ofFn (Codec.point (convert d).val xs) = xs := by
  apply List.ext_getElem
  · rw [List.length_ofFn,h]
    rfl
  intro i hi he
  rw [List.getElem_ofFn,Codec.point,List.getD_eq_getElem]

theorem point_bytes (d : LP.System) (xs : List ℚ) (h : xs.length = d.cols) :
    Codec.outputEncoding.encode (some xs) =
      result (n := d.cols) (some (Codec.point (convert d).val xs)) := by
  change true :: (Complexity.framedListEncoding Algebraic.rationalEncoding).encode xs =
    true :: _
  have he := framedVec Algebraic.rationalEncoding (Codec.point (convert d).val xs)
  rw [out_list d xs h] at he
  simp only [he,rat_bytes]
  rfl

theorem numerator {ε : Bool} {ok : Answer → Prop} :
    Builds ε ok rat (fun q => integer q.num) := by
  have h := builds (ε := ε) (ok := ok) Complexity.RationalArithmetic.numeratorComputes
  rw [funext rat_bytes,funext integer_bytes] at h
  exact h

theorem denominator {ε : Bool} {ok : Answer → Prop} :
    Binary ε ok rat Rat.den := by
  have h := builds (ε := ε) (ok := ok) Complexity.RationalArithmetic.denominatorComputes
  rw [funext rat_bytes] at h
  exact h.congr fun q => bits q.den

end Holant.Compatibility
