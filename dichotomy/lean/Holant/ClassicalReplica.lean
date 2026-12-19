import Holant.ClassicalAudience

/-!
# Transport on an edge of a cover

Replay uses separate placement colors at distinct incidences.
Opposite ends of a loop can thus be read in separate lifted
contexts while remaining dual on the shared edge.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Replay.Audience

open Conditional

variable {C D X Y : Type} {A : Audience C D} {P : Placement C D X}
  {Q : Placement C D Y} {e : X ≃ Y}

structure DualAt (A : Audience C D) (P : Placement C D X)
    (Q : Placement C D Y) (e : X ≃ Y) : Prop where
  one : ∀ {M}, A.single P M → A.single Q (mirror e M)
  two : ∀ {M}, A.double P M → A.double Q (mirror (e.prodCongr e) M)

theorem parallel.dualAt (h : A.parallel P Q) (he : Placement.Order P.dual Q e) :
    A.DualAt P Q e :=
  ⟨fun h' => h.mirror he h',fun h' => h.reverse he h'⟩

end Replay.Audience

end Holant.Pauli

