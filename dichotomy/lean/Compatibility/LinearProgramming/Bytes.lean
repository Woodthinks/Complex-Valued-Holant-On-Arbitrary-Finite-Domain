import Holant.LinearProgramOutput
import CountingLP.Holant.Complexity.FramedEncoding
import CountingLP.Holant.Complexity.FixedFieldMachines.PairEncoding

/-! Byte-for-byte agreement of the problem encodings. -/
set_option autoImplicit false
namespace Holant.Compatibility
open Computability Oracle Oracle.LP

theorem pos_bits (n : PosNum) : encodePosNum n = (n : ℕ).bits := by
  induction n with
  | one => rfl
  | bit0 a ha =>
    rw [encodePosNum,ha,PosNum.cast_bit0,← two_mul,← congr_fun Nat.bit_false,
      Nat.bits_append_bit _ _ (fun h => ((PosNum.to_nat_pos a).ne' h).elim)]
  | bit1 a ha =>
    rw [encodePosNum,ha,PosNum.cast_bit1,← two_mul,← congr_fun Nat.bit_true,
      Nat.bits_append_bit _ _ (fun _ => rfl)]

theorem bits (n : ℕ) : encodeNat n = n.bits := by
  have h : ∀ k : Num, encodeNum k = (k : ℕ).bits
    | .zero => rfl
    | .pos k => pos_bits k
  exact (h n).trans (by rw [Num.of_natCast,Nat.cast_id])

theorem framed (x y : Word) : Algebraic.frame x ++ y = Holant.Encoding.push x y := by
  induction x with
  | nil => rfl
  | cons b x ih => simp only [Algebraic.frame,List.cons_append,ih,Holant.Encoding.push]

theorem framedList {X : Type} (e : Encoding X Bool) (l : List X) :
    (Complexity.framedListEncoding e).encode l = records (l.map e.encode) := by
  change Complexity.framedListEncode e l = _
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [Complexity.framedListEncode,ih,framed,List.map_cons,records]

theorem framedVec {X : Type} {n : ℕ} (e : Encoding X Bool) (x : Fin n → X) :
    (Complexity.framedListEncoding e).encode (List.ofFn x) =
      array (fun i => e.encode (x i)) := by
  rw [framedList,List.map_ofFn]
  rfl

theorem pair {X Y : Type} (a : Encoding X Bool) (b : Encoding Y Bool) (x : X) (y : Y) :
    (Complexity.FixedFieldMachines.pairEncoding a b).encode (x,y) =
      Holant.Encoding.push (a.encode x) (b.encode y) :=
  framed _ _

theorem rat_bytes (q : ℚ) : Algebraic.rationalEncoding.encode q = rat q :=
  bits _

end Holant.Compatibility
