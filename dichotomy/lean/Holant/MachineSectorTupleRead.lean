import Holant.MachineFiniteArray
import Holant.MachineTape
import Holant.MachineRingFold

/-! A bounded sector tag selects a tuple component in finite control.
Each component retains its original, instance-dependent encoding. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Tape

variable {X K : Type} {enc : X → Word} {A : X → Type}
  (tag : X → K) (row : ∀ x,K → A x) (alphabet : ∀ x,A x → Word)

theorem selectKnown (selected : Known false (fun _ => True) enc tag)
    (component : ∀ k,Tape enc alphabet (fun x => row x k)) :
    Tape enc alphabet (fun x => row x (tag x)) :=
  selected.branch (fun k x => alphabet x (row x k)) (fun k => (component k).build)

end Holant.Oracle.Tape

namespace Holant.Oracle.Index.Item

variable {X K : Type} {enc : X → Word} {A : X → Type} {e : Index A}
  (tag : X → K) (row : ∀ x,K → A x)

theorem selectKnown (selected : Known false (fun _ => True) enc tag)
    (component : ∀ k,e.Item false (fun _ => True) enc (fun x => row x k)) :
    e.Item false (fun _ => True) enc (fun x => row x (tag x)) :=
  selected.branch (fun k x => Encoding.unary (e.slot x (row x k)).val) component

end Holant.Oracle.Index.Item

namespace Holant.Oracle.Index.RingOps
open scoped Classical

variable {X K : Type} [Fintype K] {enc : X → Word}
  {F : X → Type} [∀ x,Field (F x)] {e : Index F}
  (ops : e.RingOps false (fun _ => True) enc)
  (tag : X → K) (count : X → K → ℕ) (weight : ∀ x,K → F x)

include ops

theorem tupleNormalizer_read (selected : Known false (fun _ => True) enc tag)
    (counts : ∀ k,Counts enc (fun x => count x k)) :
    e.Item false (fun _ => True) enc
      (fun x => ∏ k : K,if tag x = k then (1 : F x) else (count x k : F x)⁻¹) := by
  apply ops.prod_fixed
  intro k
  apply Index.Item.selectKnown tag (fun x selected =>
    if selected = k then (1 : F x) else (count x k : F x)⁻¹) selected
  intro chosen
  by_cases same : chosen = k
  · simpa [same] using ops.one
  · simpa [same] using ops.inv (ops.nat (counts k))

theorem selectedTupleWeight_read (selected : Known false (fun _ => True) enc tag)
    (counts : ∀ k,Counts enc (fun x => count x k))
    (values : ∀ k,e.Item false (fun _ => True) enc (fun x => weight x k)) :
    e.Item false (fun _ => True) enc (fun x => weight x (tag x) *
      ∏ k : K,if tag x = k then (1 : F x) else (count x k : F x)⁻¹) :=
  ops.mul (Index.Item.selectKnown tag weight selected values)
    (tupleNormalizer_read ops tag count selected counts)

end Holant.Oracle.Index.RingOps
