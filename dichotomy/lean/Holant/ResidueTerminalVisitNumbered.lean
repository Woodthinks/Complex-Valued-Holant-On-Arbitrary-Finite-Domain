import Holant.ResidueTerminalVisitAnyPositions
import Holant.ResidueTerminalRoutePeerNames
import Holant.ClassicalRouteStream
import Holant.ClassicalRouteActualHistory
import Holant.ResidueTerminalVisitExit
import Holant.ResidueTerminalPointEncoding
import Holant.MachineRouteFormalWireRead

/-! Active independently labelled visits decode both formal ends to
actual physical local slots, including distinct loop incidences. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Channel.Filtration.Data Oracle.Chart Oracle.Chart.Transfer
  Oracle.Transfer Oracle.Tour Oracle.Book Many.Restart Pauli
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
  (heads : TerminalProjectors (l := l) model scan θ)

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D
local notation "Q" => Data.TerminalAlphabet.VisitRequest S d d
local instance : NeZero d := ⟨Fintype.card_ne_zero⟩


omit [(x : X) → Fintype (J x)] in
/-- Any occupied numerical visit decodes to the real physical visit
between its two formal endpoints. -/
theorem visit_present_numbered (joint : JointFrame.Aligned d
      ((Data.wireIndex S).inspect enc) (l.pull Sigma.fst) heads.P heads.guardedSlot)
    (q : Q) (active : heads.visitActive q) (live : heads.visitCompressedLive joint q) :
    let W := (model q.origin).model.scan.Selection
    ∃ (s t : W.Formal),
      Nonempty (Pauli.Sites.Selection.NumberedVisit W (fun _ => rfl) s t) ∧
      routeFormalEnd (model := model) q.origin s = q.start ∧
      routeFormalEnd (model := model) q.origin t = q.finish := by
  let x := q.origin
  let site := ((S x).formalIncidence q.start).1
  let W := (model x).model.scan.Selection
  let he : ∀ p, (model x).model.restart.sites.e p = Equiv.refl D := fun _ => rfl
  have sectors := heads.visit_compressed_sectors_live joint q live
  obtain ⟨i,j,different,start,finish⟩ := heads.visit_physical_positions q active sectors
  obtain ⟨a,labels⟩ := heads.visit_compressed_physical_row joint q live
  let s : W.Formal := ⟨⟨site,i.1⟩,i.2⟩
  let exit : W.Formal := ⟨⟨site,j.1⟩,j.2⟩
  let t : W.Formal := W.oppositeFormal he exit
  let point : W.Point := W.point site a j
  have peer : Pauli.Sites.Selection.formalAt (W.peer point) = t := by
    simpa [point,t,exit,Pauli.Sites.Selection.formalAt,Pauli.Sites.Selection.point] using
      (Pauli.Sites.Selection.formal_peer (he := he) point)
  have opposite : routeFormalEnd (model := model) x t =
      Data.formalFlip (routeFormalEnd (model := model) x exit) := by
    rw [← peer,heads.routeFormalEnd_peer x point]
    rfl
  refine ⟨s,t,⟨⟨site,i,j,different,rfl,rfl⟩⟩,start.symm,?_⟩
  rw [opposite,← finish]
  simp [Data.formalFlip]

end Holant.Oracle.Modular.TerminalProjectors
