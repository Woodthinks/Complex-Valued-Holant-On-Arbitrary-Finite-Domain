import Holant.MachineRegisteredBookPacketLines

/-! Reduction gives exactly the measured projective alphabet at the
chosen incidence. Distinct labels remain distinct after specialization. -/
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

local notation "A₀" => (n.placement.packet x hx)
local notation "U₀" => ((chosen n.placement.slots x).val)

set_option maxHeartbeats 920000 in
theorem point_packet (hp : (Fintype.card (SpaceAt x) : k) ≠ 0) :
    letI : AddCommGroup (Fin (A₀).n) := (A₀).group
    ∃ E : Projective.ReducedPacket (A₀).T n.place U₀,
      ∀ P' : Relay.Label (SpaceAt x) k,
        (∃ j,Seed.projector ((E.U j).map n.place.reduce) ((E.V j).map n.place.reduce) = P') ↔
          ∃ P,Pauli.Sites.Selection.Lines charts₀ x P ∧
            Along n.place (between U₀ (U₀)ᴴ * P * between (U₀)ᴴ U₀) P' := by
  let _ : AddCommGroup (Fin (A₀).n) := (A₀).group
  exact packet_lines (ν := n.place) (A₀).T U₀
    (Matrix.mem_unitaryGroup_iff'.mp (chosen n.placement.slots x).property) hp
    (Pauli.Sites.Selection.Lines charts₀ x)
    (fun _ => ⟨fun ⟨_,e⟩ => e,fun e => ⟨hx,e⟩⟩)
    (packet_along (n := n) x hx)

end Holant.Oracle.Modular.UniformNormalMenus.NormalBook
