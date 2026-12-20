import Holant.MachineRouteEmptyPrefix
import Holant.MachineRouteRegroupedSupport
import Holant.MachineRouteLabels

/-! Every inhabited trial needs a present initial key and a present
letter at every step, including its last transition. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Transfer
open Routing Tour

variable {K X : Type} [Field K] [DecidableEq K] {w n b d : ℕ}

theorem Visits.nonempty_of_final (T : Visits X b d K n)
    (live : 0 < (T.schedule.run.names (Fin.last (n+1))).length) :
    T.initial ≠ [] ∧ ∀ i,T.options i ≠ [] := by
  constructor
  · intro empty
    erw [T.schedule.run.names_empty_after_initial empty (Fin.last (n+1))] at live
    exact Nat.lt_irrefl _ live
  intro i empty
  erw [T.schedule.names_empty_after_option i empty (Fin.last (n+1)) i.isLt] at live
  exact Nat.lt_irrefl _ live

theorem Site.menus_of_inhabited {U : Sorted (Routing.Alphabet w)}
    (T : Site U n b d K) (guide : Guide n b) (π : Equiv.Perm (Fin d × Fin d))
    (inhabited : (T.batchRegrouped guide π).inhabited) (q : Fin guide.tickets.length) :
    let p := guide.routeAt q
    T.initial (p.position 0) ≠ [] ∧
      ∀ i,T.options (p.position i) (p.position (finRotate _ i)) ≠ [] :=
  (T.data (guide.routeAt q)).nonempty_of_final (inhabited q (Fin.last _))

end Holant.Oracle.Transfer
