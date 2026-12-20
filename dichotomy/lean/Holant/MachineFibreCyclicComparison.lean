import Holant.MachineFibrePureTrace
import Holant.MachineFibreCyclicRouting

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace Holant.Oracle.Transfer.ActualVisits
open Matrix Tour ClassicalSum.Cycle ClassicalSum.Cycle.Transition
  Oracle.Chart.Transfer Pauli.Route
open scoped Classical

variable {X I L Ω D : Type} [Field L] [Field Ω] [Fintype D]
  {m n t r d : ℕ} {T : Local X I n t r L} {G : Guide n t} {x : X}
  (A : ActualVisits T G x) (P : Pairing m) (e : Fin m ↪o Fin n)
  (num : Fin r ≃ D × D) (j : L →+* Ω)

namespace PureSlots
variable {A P e num j} {entries : End m → Matrix (Fin d) (Fin d) Ω}
  (S : A.PureSlots P e num j entries)

variable {K : Type} [Field K] (f : K →+* L) (N : End m → Matrix (Fin d) (Fin d) K)

/-- The comparison passes through the two coefficient embeddings. -/
theorem compare_cyclic
    (H : A.CyclicRouting P e) (hd : (d : L) ≠ 0)
    (S : A.PureSlots P e num j (fun s => (N s).map (j.comp f)))
    (q : Tour.Path m) (follows : q.Follows P) :
    partialTrace ((A.returnBox (q.onWires e)).submatrix (numberedRegroup num) (numberedRegroup num)) ≠ 0 ↔
      Guide.trace N q ≠ 0 := by
  let R := H.native f N hd
  have read := (R.return_test_overfield num j (q.onWires e)).symm
  rw [R.mapped_return] at read
  have native := S.cycle q follows
  have mapTrace : Guide.trace (fun s => (N s).map (j.comp f)) q = (j.comp f) (Guide.trace N q) := by
    let walk : Walk K := ⟨d,q.steps,N ∘ q.position⟩
    change (walk.change (j.comp f)).value = (j.comp f) walk.value
    rw [Walk.value_correct,Walk.change_contraction,← Walk.value_correct]
  dsimp only at native
  rw [mapTrace,map_ne_zero_iff _ (j.comp f).injective] at native
  exact read.trans native

end PureSlots
end Holant.Oracle.Transfer.ActualVisits
