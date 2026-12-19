import Holant.MachineWeylPermutation
import Holant.MachineWiringLine

/-!
# Reindexing the physical line table

The entries of the original product of physical observables are
precisely the computed entries after independent reindexing on each
edge. The argument also covers loops at a single vertex.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Quadratic.Mixed.WeylNetwork.Register
open Matrix Oracle.Chart.Weyl
attribute [local instance] portFinite portDecidable portGroup

variable {k L : Type} [Field k] (R : Register k) {d b : ℕ}
  (N : R.Naming L d b) {J : Fin R.n → Type}
  (A H : ∀ e, J e → Matrix (R.D e) (R.D e) k)

def actual (s : ∀ e, J e) : R.Operators := fun a j =>
  let e := R.p ⟨a,j⟩
  if e.2 then H e.1 (s e.1) else A e.1 (s e.1)

theorem physical {z : Label R.G R.B} {s : ∀ e, J e} {u : Fin R.n → k}
    (scales : ∀ e, u e ≠ 0 ∧
      op (R.P e) (R.U e) (R.V e) (z e) = u e • A e (s e) ∧
      partner (R.P e) (R.U e) (R.V e) (z e) = (u e)⁻¹ • H e (s e)) :
    R.sample (R.observables z) = R.sample (R.actual A H s) := by
  apply R.sample_rescaled (fun e t => if t then (u e)⁻¹ else u e)
  · exact fun e => inv_mul_cancel₀ (scales e).1
  intro a j
  simp only [observables,actual,out,into,shift,frequency]
  split
  · exact (scales _).2.2
  · exact (scales _).2.1

theorem permute [DecidableEq k] [∀ e, Fintype (J e)] [∀ e, Nonempty (R.D e)]
    (up : ∀ e, Fintype.card (R.B e) ≤ Fintype.card (R.D e))
    (size : ∀ e, Fintype.card (J e) = Fintype.card (R.D e) ^ 2)
    (inv : ∀ e i, (A e i)ᵀ * H e i = 1)
    (lines : ∀ e, Refines (R.Q e) (A e)) :
    ∃ σ : ∀ e, R.G e × R.B e ≃ J e, ∀ z : Label R.G R.B,
      (R.assemble N).line (N.encode z) =
        R.sample (R.actual A H (fun e => σ e (z e))) := by
  choose σ u h using fun e =>
    (R.fitted e).enumerate (R.hB e) (up e) (size e) (inv e) (lines e)
  refine ⟨σ,fun z => (R.line N z).trans ?_⟩
  exact R.physical A H (u := fun e => u e (z e)) (fun e => h e (z e))

end Holant.Quadratic.Mixed.WeylNetwork.Register
