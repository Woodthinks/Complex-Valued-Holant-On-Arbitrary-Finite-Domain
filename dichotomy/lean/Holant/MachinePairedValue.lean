import Holant.MachineOriented
import Holant.MachineCycleValue

/-!
# Pure positions as a list of walks

A local pair is read in the orientation of the traversal. Reversing
it transposes the corresponding matrix. Each pair and each variable
appear once.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Tour.Pairing
open ClassicalSum.Cycle

variable {n d : ℕ} {K : Type} [Field K] (P : Pairing n)
variable (M : End n → Matrix (Fin d) (Fin d) K)
variable (q : End n → Prop) [DecidablePred q]

def network := ∑ x : Fin n → Fin d, ∏ s : {s // q s}, M s.val (x s.val.1) (x (P.join s.val).1)
def walks := route P.cycleMap (M ∘ P.lead)

theorem trace_formula (hM : ∀ s, M (P.join s) = (M s).transpose)
    (hq : ∀ s, q (P.join s) ↔ ¬q s) :
    P.network M q = Walk.product (P.walks M) := by
  rw [walks,← scalar_eq,scalar,network]
  apply Finset.sum_congr rfl
  intro x _
  rw [← (P.enumerate q hq).prod_comp (fun s => M s.val (x s.val.1) (x (P.join s.val).1))]
  apply Finset.prod_congr rfl
  intro i _
  change M (P.select q i) (x (P.select q i).1) (x (P.join (P.select q i)).1) =
    M (P.lead i) (x i) (x (P.join (P.lead i)).1)
  unfold select
  split
  · rw [lead_fst]
  · rw [hM,Matrix.transpose_apply,P.twice,lead_fst]

end Holant.Oracle.Tour.Pairing
