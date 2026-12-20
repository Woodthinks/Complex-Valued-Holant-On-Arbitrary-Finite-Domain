import Holant.MachineRegisteredTrialPure
import Holant.ResidueTerminalRoutePeerNames
import Holant.ResidueTerminalVisitPhysicalActive
import Holant.ClassicalRoutePrefix

/-! The outgoing point in a numbered visit is the physical peer, including the wire label and the selected slot. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 500000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Channel.Filtration.Data Oracle.Chart Oracle.Chart.Transfer
  Oracle.Transfer Oracle.Tour Oracle.Book Many.Restart Pauli Pauli.Sites.Selection
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M N : FiniteForm.Menu} {E : Set ℂ}

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D
local notation "Q" => Data.TerminalAlphabet.VisitRequest S d d
local notation "code" => Data.TerminalAlphabet.visitRequestCode («S» := S) (a := d) (b := d) enc

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M)
    (L := UniformNormalMenus.bookPalette D b M N) (E := UniformNormalMenus.bookExclusions D b M N E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)
  (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst)
    heads.P heads.guardedSlot)
  (book : ∀ x,UniformNormalMenus.NormalBook (model x).model)

  (selected : ∀ q : heads.VisitPure (heads.visitCompressedLive joint) (heads.visitNumericalBond joint),
    Key (Fintype.card D) (Fintype.card (D × D)) (J q.val.origin))
  (x : X)

local notation "W₀" => (model x).model.scan.Selection
local notation "f₀" => heads.bookInput book x
local notation "ν₀" => (model x).model.place
local notation "e₀" => Pauli.Sites.Selection.matrixAlphabet D
local notation "native₀" => ((book x).formalNativeSpinFrame (model x).playback (model x).gauge)
local notation "read₀" => (Pauli.Route.Comparison.ofSpinFrames e₀ (ν₀).A.subtype (ν₀).reduce
  (θ x).toRingHom Subtype.val_injective).reads
local notation "pure₀" => heads.visitNumericalBond joint
local notation "live₀" => heads.visitCompressedLive joint

open ClassicalSum.Cycle ClassicalSum.Cycle.Transition

local notation "H₀" => (model x).model.restart.valid
local notation "name₀" => heads.routeBlockNames x
local notation "hF₀" => (heads.bookInput_flat book x)

variable {p : X → ℕ} [∀ x,CharP (Ω x) (p x)] [∀ x,CharP (J x) (p x)]
  (large : ∀ x,(Fintype.card D)^2 < p x)


abbrev trialExit (v : Fin (G x).vertices) (j : (W₀).Positions v) (a : (W₀).LabelsAt v) :
    (W₀).Point :=
  pointAt ((W₀).oppositeFormal (fun _ => rfl) ⟨⟨v,j.1⟩,j.2⟩)
    (((W₀).wireIndex (fun _ => rfl) ⟨v,j.1⟩).label (a j.1))

theorem trial_exit_peer (v : Fin (G x).vertices) (j : (W₀).Positions v) (a : (W₀).LabelsAt v) :
    trialExit (model := model) x v j a = (W₀).peer ((W₀).point v a j) := by
  obtain ⟨_,g⟩ := to_peer ((W₀).point v a j)
  exact g.indices (fun _ => rfl)

omit [(x : X) → Fintype (J x)] in
theorem trial_exit_encoded (v : Fin (G x).vertices) (i j : (W₀).Positions v)
    (a : (W₀).LabelsAt v) :
    let q := heads.physicalVisitRequest x ((W₀).point v a i) a j
    (q.finish,visitTarget q) = heads.encodePoint x (trialExit (model := model) x v j a) := by
  intro q
  rw [trial_exit_peer,heads.encodePoint_peer]
  exact Prod.ext rfl (heads.physicalVisitRequest_target_point x ((W₀).point v a i) a j)

include heads in
omit [(x : X) → Fintype (J x)] in
theorem trial_opposite_end (v : Fin (G x).vertices) (j : (W₀).Positions v)
    (a : (W₀).LabelsAt v) :
    routeFormalEnd (model := model) x ((W₀).oppositeFormal (fun _ => rfl) ⟨⟨v,j.1⟩,j.2⟩) =
      Data.formalFlip (routeFormalEnd (model := model) x ⟨⟨v,j.1⟩,j.2⟩) := by
  change (heads.encodePoint x (trialExit (model := model) x v j a)).1 = _
  rw [trial_exit_peer,heads.encodePoint_peer]
  rfl


end Holant.Oracle.Modular.TerminalProjectors
