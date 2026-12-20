import Holant.ClassicalRouteActualPath
import Holant.ResidueTerminalVisitLabelsPhysical
import Holant.ResidueTerminalPointWire
import Holant.ResidueTerminalPointEncoding
import Holant.ResidueTerminalPointBond
import Holant.ClassicalFlowPeer
import Holant.ChannelFlagWalkWire
import Holant.ClassicalRouteBondPoint

/-! Transport the two orientations of a physical wire to the single
formal-end flip used by the machine point graph. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1900000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Channel.Filtration.Data Oracle.Chart Oracle.Chart.Transfer
  Oracle.Transfer Oracle.Tour Oracle.Book Many.Restart Pauli Pauli.Sites.Selection
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {enc : X → Word} {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}
  {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M) (L := L)
    (E := E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ) (x : X)

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "W" => (model x).model.scan.Selection

include heads in
omit [(x : X) → Fintype (J x)] in
/-- A physical wire preserves its numerical sector name and flips its
formal end, including both independent incidences of a loop. -/
theorem routeFormalEnd_peer (u : (W).Point) :
    routeFormalEnd (model := model) x (Pauli.Sites.Selection.formalAt ((W).peer u)) =
      formalFlip (routeFormalEnd (model := model) x (Pauli.Sites.Selection.formalAt u)) := by
  have h := congrArg Prod.fst (heads.encodePoint_peer x u)
  exact h

omit [(x : X) → Fintype (J x)] in
theorem routeBlockNames_peer (u : (W).Point) :
    heads.routeBlockNames x (Pauli.Sites.Selection.formalAt ((W).peer u))
        (Pauli.Sites.Selection.sectorAt ((W).peer u)) =
      heads.routeBlockNames x (Pauli.Sites.Selection.formalAt u)
        (Pauli.Sites.Selection.sectorAt u) := by
  have h := congrArg Prod.snd (heads.encodePoint_peer x u)
  exact h

omit [(x : X) → Fintype (J x)] in
/-- The numerical target label is the physical label after crossing
the outgoing wire. -/
theorem physicalVisitRequest_peer_target (u : (W).Point) (a : (W).LabelsAt u.1.1)
    (j : (W).Positions u.1.1) :
    visitTarget (heads.physicalVisitRequest x u a j) =
      heads.routeBlockNames x (Pauli.Sites.Selection.formalAt ((W).peer ((W).point u.1.1 a j)))
        (Pauli.Sites.Selection.sectorAt ((W).peer ((W).point u.1.1 a j))) := by
  rw [heads.physicalVisitRequest_target_point x u a j,heads.routeBlockNames_peer x]
  rfl

end Holant.Oracle.Modular.TerminalProjectors
