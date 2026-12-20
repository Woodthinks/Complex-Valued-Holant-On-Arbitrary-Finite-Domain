import Holant.MachineRegisteredBookPacketSource

/-! A complete set of integral projectors, specified by its membership
predicate, yields the same predicate after scaling and reduction. -/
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

theorem packet_lines {X G : Type} [Fintype X] [DecidableEq X] [Fintype G] [AddCommGroup G]
    {ν : Place k} (T : Projective X G) (U : Channel.Op X)
    (valid : Uᴴ * U = 1) (hp : (Fintype.card X : k) ≠ 0)
    (lines : Relay.Label X ℂ → Prop) (listing : ∀ P,lines P ↔ ∃ j,P = T.lineProjector j)
    (source : ∀ j,∃ P,Along ν (T.changed U Uᴴ j) P) :
    ∃ E : Projective.ReducedPacket T ν U,
      ∀ P' : Relay.Label X k,
        (∃ j,Seed.projector ((E.U j).map ν.reduce) ((E.V j).map ν.reduce) = P') ↔
          ∃ P,lines P ∧ Along ν (between U Uᴴ * P * between Uᴴ U) P' := by
  choose proj ht using source
  obtain ⟨E,read⟩ := T.reduced_packet ν (mul_eq_one_comm.mp valid) valid hp ht
  refine ⟨E,fun P' => ?_⟩
  constructor
  · rintro ⟨j,rfl⟩
    rw [read]
    exact ⟨T.lineProjector j,(listing _).mpr ⟨j,rfl⟩,ht j⟩
  · rintro ⟨P,hit,h⟩
    obtain ⟨j,rfl⟩ := (listing _).mp hit
    exact ⟨j,(read j).trans (packet_unique (ht j) h)⟩

end Holant.Oracle.Modular.UniformNormalMenus.NormalBook
