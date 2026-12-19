import Holant.ListedLive
import Holant.MachineFieldExtension

/-! A computed field extension uses the original graph and port names.
Only the field codes and the numerical coefficients are transported. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration.Data
open Oracle
open scoped Classical

variable {X D : Type} [Fintype D] {S : X → Data D} {L : X → Type}
  [∀ x, Field (L x)] [∀ x, Fintype (L x)]
  (f : Oracle.Index L) (φ : ∀ x,(S x).K →+* L x)

def extendCoefficients (x : X) : Data D where
  K := L x
  q := f.length x
  code := f.slot x
  C := (S x).C
  W := (S x).W
  I := (S x).I
  wires := (S x).wires
  nodes := (S x).nodes
  pos := (S x).pos
  pin := (S x).pin
  label := (S x).label
  table := fun v z => φ x ((S x).table v z)

theorem extendCoefficients_value (x : X) :
    (extendCoefficients f φ x).value = φ x (S x).value := by
  change (∑ z : (S x).C → D, ∏ v, φ x ((S x).table v (fun i => z (Physical.edge (S x).pin v i)))) =
    φ x (∑ z : (S x).C → D, ∏ v, (S x).table v (fun i => z (Physical.edge (S x).pin v i)))
  simp only [map_sum,map_prod]

variable {enc : X → Word} [∀ x, Algebra (S x).K (L x)]

theorem InputData.extendCoefficients (h : InputData enc S) (extension : Extension.Indexed enc (order S) f) :
    InputData enc (Data.extendCoefficients f (fun x => algebraMap (S x).K (L x))) where
  ops := extension.field
  wires := h.wires
  nodes := h.nodes
  bound := h.bound
  pos := h.pos
  pin := h.pin
  labels := h.labels
  entries r v z hr hv hz := extension.embed r _ hr (h.entries r v z hr hv hz)

end Holant.Channel.Filtration.Data
