import Holant.MachineRegisteredReducedPacketLift
import Holant.ChannelFlagRegisteredLineMenu
import Holant.ScalarBookedData
import Holant.MachineRoutePoweredEmbedding
import Holant.MachineRelaySites

/-! Specialization at every witnessed incidence, before any selection of
a global configuration of blocks. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1150000
noncomputable section

namespace Holant.Oracle.Modular.UniformNormalMenus.NormalBook
open Matrix Channel Pauli Cook.Directed Descent Channel.Filtration Many.Restart
  Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed Change
open Channel.Filtration.ReplayOp
open scoped Classical

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {G : Instance F} {k : Type} [Field k] {b : ℕ}
  {M J R : FiniteForm.Menu} {period : ℕ} {positive : 0 < period}
  {y : Physical.Input k D (ports G)}
  {n : EmpiricalScan.NormalModel (Many.ends G) b M (bookPalette D b M J)
    (bookExclusions D b M J (coverExclusions D b M J R positive)) y}
  (book : NormalBook n)
open Oracle.Chart Oracle.Chart.Transfer

local notation "W" => n.scan.Selection
local notation "charts₀" => (fun p => (n.placement.charts p).F)

variable (x : (n.scan.Selection).Point) (hx : (n.scan.Selection).witnessed x)

theorem packet_along (j : Fin (n.placement.packet x hx).n) :
    ∃ P : Relay.Label (SpaceAt x) k,Along n.place (n.placement.rowRegister x hx j) P := by
  have integral (p t : SpaceAt x × SpaceAt x) : n.placement.rowRegister x hx j p t ∈ n.place.A := by
    have listed := n.placement.rowRegister_entry x hx j p t
    by_cases zero : n.placement.rowRegister x hx j p t = 0
    · simp [zero]
    · have good := n.conditions.extraUnits _ (.inr (.inr (.inr (.inl listed)))) zero
      exact (n.place.A.valuation_le_one_iff _).mp good.le
  let L : Relay.Label (SpaceAt x) n.place.A :=
    Matrix.of fun p t => ⟨n.placement.rowRegister x hx j p t,integral p t⟩
  exact ⟨L.map n.place.reduce,L,rfl,rfl⟩

theorem packet_unique {Y : Type} {ν : Place k} {Q : Matrix Y Y ℂ} {A B : Matrix Y Y k}
    (ha : Along ν Q A) (hb : Along ν Q B) : A = B := by
  obtain ⟨U,s,r⟩ := ha
  obtain ⟨V,t,p⟩ := hb
  have eq : U = V := Matrix.ext fun i j =>
    ν.A.subtype_injective (congrFun (congrFun (s.trans t.symm) i) j)
  exact r.symm.trans (eq ▸ p)

end Holant.Oracle.Modular.UniformNormalMenus.NormalBook
