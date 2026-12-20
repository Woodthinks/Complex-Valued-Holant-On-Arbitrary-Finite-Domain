import Holant.ResiduePhasePortFrame
import Holant.ResidueTerminalVisitBranchPure
import Holant.ClassicalRouteSpinComparison
import Holant.ClassicalRoutePointSlot

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel Channel.Filtration Channel.Filtration.Physical
  Oracle.Chart Oracle.Chart.Transfer Oracle.Chart.JointFrame Oracle.Chart.Weyl Oracle.Tour Oracle.Book
  Oracle.Transfer Descent Many.Restart Pauli Pauli.Sites.Selection Change UniformNormalMenus
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  {p : X → ℕ} [∀ x,CharP (Ω x) (p x)] [∀ x,CharP (J x) (p x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M N R : FiniteForm.Menu} {period : ℕ} {positive : 0 < period}

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M)
    (L := bookPalette D b M N) (E := bookExclusions D b M N (coverExclusions D b M N R positive)) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)
  (joint : Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst) heads.P heads.guardedSlot)

namespace VisitBranch
attribute [local instance] VisitBranch.letterNonempty
variable [∀ x,Algebra (J x) (Ω x)] [∀ x,IsScalarTower (K x) (J x) (Ω x)]
  (large : ∀ x,(Fintype.card D) ^ 2 < p x) (small : ∀ x,(Fintype.card D) < p x)
  (t : Oracle.Sizes × (ℕ × ℕ × ℕ × ℕ)) (first : Input heads joint t)

local notation "box" => Fintype.card (D × D)
local notation "idx" => Pauli.Sites.Selection.matrixAlphabet D
local notation "sel" => (fun x => (model x).model.scan.Selection)
local notation "run" => (fun x => (model x).model.scan.r.updated (model x).model.scan.adjusted)
local notation "sp" => (fun x => fun q : Σ v,Holant.Oracle.Modular.ports (G x) v => ((model x).playback.frame (model x).gauge q).routeSpin)

/-- The same physical transition in the two ordinary port frames,
including the dual orientation on the target. -/
def MeasuredRow (x : X) (key : Key d box (J x)) (v : Fin (G x).vertices)
    (a : (sel x).LabelsAt v) (r s : (sel x).Positions v)
    (t : ∀ w,Channel.Filtration.Local.Directions ((model x).model.scan.r.localDirections w)) : Prop :=
  ∀ c : ℂ,∀ h : Change.Ready (c • (sel x).ketAt (run x t) v a),h.Bond r s →
    (Pauli.Route.Comparison.ofSpinFrames idx (model x).model.place.A.subtype
      (model x).model.place.reduce (θ x).toRingHom Subtype.val_injective).reads
      (sp x ⟨v,r.1⟩) (sp x ⟨v,s.1⟩).dual
      (((sel x).transition (run x t) v r s a).submatrix
        ((idx).prodCongr idx) ((idx).prodCongr idx)) key.2.2

end VisitBranch
end Holant.Oracle.Modular.TerminalProjectors
