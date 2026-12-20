import Holant.MachineFibreLoadLive
import Holant.MachineFibreCyclicComparison

/-! A registered return is tested only after the live register has been
detected. Its positions outside the compact circle are precisely the
positions where the extended coefficients are identity matrices. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Transfer.ActualVisits
open Matrix Tour ClassicalSum.Cycle
variable {X I K : Type} [Field K] {n b r m : ℕ}
  {T : Local X I n b r K} {G : Guide n b} {x : X}
  (A : ActualVisits T G x) (e : Fin m ↪o Fin n)

def RegisteredReturns (π : Equiv.Perm (Fin r × Fin r)) : Prop :=
  ∀ p : Tour.Path n,p.Proper → G.Permits p → (p.position 0).1 ∉ Set.range e →
    (∀ i,A.pure (p.position i) (p.position (finRotate _ i))) →
      partialTrace ((A.returnBox p).submatrix π π) ≠ 0

end Holant.Oracle.Transfer.ActualVisits
