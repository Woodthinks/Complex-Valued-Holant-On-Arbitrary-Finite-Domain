import Holant.MachineFiniteTags
import Holant.MachineRegisterFibreRead

/-! Convert the solver's canonical finite enumeration back to the
ordinary digit of a bounded physical fibre slot. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Oracle
open scoped Classical

variable {X : Type} {enc : X → Word} {n : X → ℕ} {d : ℕ}
  (value : ∀ x,Fin (n x))

theorem finiteDigit_read (size : Counts enc n)
    (ordinal : Counts enc (fun x => (Fintype.equivFin (Fin (n x)) (value x)).val))
    (bound : ∀ x,n x ≤ d) : Counts enc (fun x => (value x).val) := by
  have knownSize : Tests enc n := size.limited bound
  have tagged : Tests enc (fun x => (⟨n x,value x⟩ : Σ n,Fin n)) :=
    Known.typed (A := Fin) knownSize ordinal (fun x => by simpa using bound x)
  exact (tagged.map fun z => z.2.val).number id

end Holant.Oracle
