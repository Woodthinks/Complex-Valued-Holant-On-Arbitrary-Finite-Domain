import Holant.ResidueBookedEvaluation
import Holant.PackedTerminalTrace
import Holant.ScalarEmpiricalResidue
import Holant.ResidueTerminalAlphabet
import Holant.ClassicalRouteCatalogTransport
import Holant.MachineRouteRegroupedSupport

/-! The sector trace is the labelled sum in the physical alphabet. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace Holant.Channel.Filtration.Packed
open Matrix Physical Oracle.Chart.Weyl
open scoped Classical

variable {C D W k : Type} [Field k] [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  [Fintype W] {I : W → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  (pin : (Σ v,I v) ≃ C × Bool)

omit [(v : W) → Fintype (I v)] [(v : W) → DecidableEq (I v)] in
theorem sectorTrace_labelled {J : C → Type} (M : ∀ e,J e → D → Prop)
    (q : ∀ e,J e) (f : Physical.Input k D I) :
    sectorTrace (fun e => Matrix.diagonal (fun x => if M e (q e) x then 1 else 0)) (Physical.pack pin f) =
      Many.Local.labelledSum pin J M q f := by
  unfold sectorTrace
  have mask : kron (fun e => Matrix.diagonal (fun x => if M e (q e) x then (1 : k) else 0)) =
      Matrix.diagonal (fun z : C → D => ∏ e,if M e (q e) (z e) then 1 else 0) := by
    ext x y
    by_cases h : x = y
    · subst y
      simp only [kron,Matrix.of_apply,Matrix.diagonal_apply_eq]
    · obtain ⟨c,hc⟩ := Function.ne_iff.mp h
      simp only [kron,Matrix.of_apply,Matrix.diagonal_apply_ne _ h]
      exact Finset.prod_eq_zero (Finset.mem_univ c) (Matrix.diagonal_apply_ne _ hc)
  rw [mask]
  unfold Matrix.trace Many.Local.labelledSum
  refine Finset.sum_congr (by ext; simp) ?_
  intro z _
  rw [Matrix.diag_apply,Matrix.diagonal_mul]
  change (∏ e,if M e (q e) (z e) then 1 else 0) *
    (∏ v,f v (Many.Local.layout pin (z,z) v)) = _
  rw [Fintype.prod_ite_zero,Finset.prod_const_one]
  split <;> simp_all

end Holant.Channel.Filtration.Packed
