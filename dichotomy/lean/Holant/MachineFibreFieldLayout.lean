import Holant.MachineFibreJointCoordinates
import Holant.PackedFieldData

/-! Extending the coefficient field keeps the same physical slots,
matching, retained books, and input-port reads. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Channel.Filtration.Data.BondLayout
open Oracle
open scoped Classical

variable {X D : Type} [Fintype D] {S : X → Data D} {L : X → Type}
  [∀ x,Field (L x)] [∀ x,Fintype (L x)] [∀ x,Algebra (S x).K (L x)]
  {enc : X → Word} {f : Oracle.Index L} {a : ℕ}
  (layout : ∀ x,BondLayout (S x) a)

def extendCoefficients (x : X) :
    BondLayout (Data.extendCoefficients (S:=S) f (fun x => algebraMap (S x).K (L x)) x) a where
  bond := (layout x).bond
  degree := (layout x).degree
  proper := (layout x).proper
  symm := (layout x).symm
  unique := (layout x).unique
  sameSite := (layout x).sameSite
  opposite := (layout x).opposite

theorem Reads.extendCoefficients (reads : Reads enc layout)
    (extension : Extension.Indexed enc (order S) f) :
    Reads enc (BondLayout.extendCoefficients (f := f) layout) where
  input := reads.input.extendCoefficients f extension
  bond r s t hr hs ht := reads.bond r s t hr hs ht
  degree r i hr hi := reads.degree r i hr hi

omit [Fintype D] in
theorem extendCoefficients_retained (x : X) (i : Fin ((S x).formalSize a)) :
    (BondLayout.extendCoefficients (f := f) layout x).IsRetained i ↔ (layout x).IsRetained i := Iff.rfl

omit [Fintype D] in
theorem extendCoefficients_pure (x : X) (i : Fin ((S x).formalSize a)) :
    (BondLayout.extendCoefficients (f := f) layout x).IsPure i ↔ (layout x).IsPure i := Iff.rfl

end Holant.Channel.Filtration.Data.BondLayout
