import Holant.ChannelFlagRegisteredCoverFit
import Holant.ScalarCoverRegisters

/-! Reindex the calibrated line projector by the same equivalence that
reindexes the retained physical ket on a numbered cover. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace Holant.Many.Restart.EmpiricalScan.Placed

open Matrix Pauli Cook.Directed Channel Gauge Channel.Filtration
open Channel.Filtration.Physical (Input)
open Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed Oracle.Chart.Weyl
open scoped Classical

variable {C D W k : Type} [Field k] [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype W] [DecidableEq W]
  {I : W → Type} [∀ u,Fintype (I u)] [∀ u,DecidableEq (I u)]
  {v : Descent.Place k} {pin : (Σ u,I u) ≃ C × Bool} {X : Input v.A D I}
  {d : Data v pin X} {b : ℕ} {s : EmpiricalScan d b} {M : FiniteForm.Menu} (P : s.Placed M)
  {Ω : Type} {f : Input ℂ D I}
  (edge : C → Equiv.Perm Ω) (x : Ω → ∀ v, Occupied s.Selection f v)
  (h : ∀ q e, (P.viewed.branchNetwork f).label e true
    (x (edge e q) ((P.viewed.branchNetwork f).site e true)) =
      (P.viewed.branchNetwork f).label e false (x q ((P.viewed.branchNetwork f).site e false)))
  (avail : ∀ v, Assembly.Available (d.sites.P v) d.pool (f v))
  {nv ne : ℕ} {shape : Fin nv → ℕ}
  (sites : Fin nv ≃ Ω × W) (positions : ∀ a, Fin (shape a) ≃ ↥(Plan.Viewed.retained x (sites a)))
  (wires : P.viewed.KeptWire edge x ≃ Fin ne)

theorem numbered_register_fit (a : Fin nv) (j : Fin (shape a)) :
    let i := positions a j
    let pin := P.viewed.registeredWiring edge x h d.aligned sites positions wires ⟨a,j⟩
    let e := wires.symm pin.1
    let loc := coverLocal x (sites a) i
    let hl := coverLocalWitness x avail (sites a) i
    let head := P.coverHead edge x e
    let hh := P.coverHeadWitness edge x h avail e
    let p := P.viewed.registeredSlot edge x h d.aligned sites positions wires a j
    let Q := P.rowRegister loc hl
    let R := P.rowRegister head hh
    let T := if pin.2 then Oracle.Chart.Weyl.opposite R else R
    ∀ l, ∃ m, Q m = (T l).submatrix (p.prodCongr p) (p.prodCongr p) := by
  intro i slot e loc hl head hh p Q R T
  have he : e = P.viewed.keptWireAt edge x h d.aligned (sites a) i :=
    (wires.symm_apply_apply ((P.viewed.keptEnds edge x h d.aligned ⟨sites a,i⟩).1)).trans
      (P.viewed.keptEnds_wireAt edge x h d.aligned (sites a) i)
  have hp (z : SpaceAt loc) : HEq (p z) z := by
    change HEq (cast _ (P.viewed.axisRead edge x h (sites a) i.val z)) z
    exact (cast_heq _ _).trans (P.viewed.axisRead_heq edge x h (sites a) i.val z)
  exact P.cover_register_reindex edge x h avail (sites a) i e he p hp

end Holant.Many.Restart.EmpiricalScan.Placed
