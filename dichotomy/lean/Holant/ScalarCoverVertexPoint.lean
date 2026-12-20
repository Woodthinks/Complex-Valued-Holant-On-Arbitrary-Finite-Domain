import Holant.ScalarCoverPointMask
import Holant.ScalarCoverVertexFixed
import Holant.ScalarCoverVertexPort

/-! The selected physical projector fixes the actual integral letter
at each forward incidence, in the native word order. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 480000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Tour Many.Restart
  Pauli Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed
open scoped Classical

open UniformNormalMenus
variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Holant.Alphabet D} {T : Integral.Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Algebra (K x) (J x)]
  {p : X → ℕ}
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M N R : FiniteForm.Menu} {period : ℕ} {positive : 0 < period}
  {model : ∀ x,EvaluationModel (G:=G x) (K:=K x) (Ω:=Ω x) (b:=b) (M:=M)
    (L:=bookPalette D b M N) (E:=bookExclusions D b M N (coverExclusions D b M N R positive)) (z x).2}
  {scan : TerminalScan (ρ:=ρ) (e:=e) (i₀:=i₀) (enc:=enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l:=l) model scan θ)

local notation "d" => Fintype.card D
local instance : NeZero (Fintype.card D) := ⟨Fintype.card_ne_zero⟩

variable (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc)
      (l.pull Sigma.fst) heads.P heads.guardedSlot)
  (x : X)

local notation "pin" => Many.ends (G x)
local notation "W" => (model x).model.scan.Selection
local notation "B" => (model x).model.placement.viewed

variable (v : Fin (G x).vertices)

open Channel Channel.Filtration.Physical Channel.Filtration.Controlled
open Oracle.Chart.JointFrame Oracle.Chart.Transfer Oracle.Chart.Weyl Pauli.Change

variable [∀ u,CharP (Ω u) (p u)] (a : (model x).model.scan.Selection.LabelsAt v) (i : ports (G x) v)
local notation "place₀" => (localHead (T:=T) (ρ:=ρ) (e:=e) (i₀:=i₀) (z:=z) (G:=G) x v i)
local notation "rename₀" => ((B).rename ⟨v,i⟩)
local notation "source₀" => ((W).item ⟨v,i⟩)
local notation "target₀" => ((terminalHead model (place₀)).U)
local notation "j₀" => (heads.localBlockEquiv x v i (a i))
local notation "tag₀" => (heads.tag (place₀) (j₀))
local notation "axis₀" => (show (source₀).L.I ≃ (target₀).L.I from (rename₀).axis)
local notation "slot₀" => (heads.numberedSlots (place₀))
local notation "number₀" => ((axis₀).toEmbedding.trans (slot₀))
local notation "here₀" => ((source₀).L.T (a i))
local notation "cell₀" => (heads.portCell x v i (a i))
local notation "map₀" => ((θ x).toRingHom)

open Channel.Filtration.ReplayOp
local notation "n₀" => ((model x).model)
local notation "phase₀" => ((n₀).scan.r.updated (n₀).scan.adjusted (n₀).phase)
local notation "actual₀" => (headAt (pin) (place₀).2)
local notation "point₀" => (fun t : (source₀).L.I =>
  (⟨(actual₀),(tag₀),(axis₀) t⟩ : (W).Point))

variable (pop : ∀ c,0 < (Data.TerminalAlphabet.labels heads.P ⟨x,c⟩).length)
  (u : heads.PointLines x)

omit [Fintype D] [DecidableEq D] [Nonempty D] in
private theorem along_back {Y Z k : Type} [Field k] {ν : Descent.Place k}
    {A : Relay.Label Y ℂ} {M : Relay.Label Y k} (e : Z ≃ Y) (along : Along ν A M) :
    let p := e.prodCongr e
    Along ν A ((M.submatrix p p).submatrix p.symm p.symm) := by
  dsimp only
  rw [Matrix.submatrix_submatrix,Equiv.self_comp_symm]
  exact along

omit [Fintype D] [DecidableEq D] [Nonempty D] in
private theorem direct_fixed {Y Z k : Type} [Field k] [Fintype Y] [Fintype Z]
    {ν : Descent.Place k} (e : Z ≃ Y) (P : Relay.Label Y k) (H : LetterLift ν Y) (b : Bool)
    (direct : b = false) (fixed : P *ᵥ flat (H.U.map ν.reduce) = flat (H.U.map ν.reduce)) :
    let U := (H.localOp b e).map ν.reduce
    P.submatrix (e.prodCongr e) (e.prodCongr e) *ᵥ flat U = flat U := by
  subst b
  exact fixed_reindex e P (H.U.map ν.reduce) fixed

set_option maxHeartbeats 480000 in
theorem portLetter_point (t : (source₀).L.I) (large : d < p x)
    (active : (W).hit (phase₀) ((point₀) t))
    (direct : ((pin) ⟨v,i⟩).2 = false) {Q : Relay.Label D (J x)}
    (read : heads.pointHolds (place₀) ((number₀) t) (j₀)
      (heads.axisLabel x pop u ((place₀).2,(number₀) t) (j₀).val) Q) :
    let native := heads.physicalPortMaskRouteSlot x v a i t large
    let U := (heads.portLetter x v i (a i) pop u t large).map (n₀).place.reduce
    ∃ P : Relay.Label ((here₀) t) (Ω x),
      Q.map (map₀) = native.U * P * native.V ∧ P *ᵥ flat U = flat U := by
  let mark := hit_witnessed (n₀).restart.valid ((n₀).scan.flat (n₀).phase) ((point₀) t) active
  have spec := heads.wireLetter_spec x (place₀).2 (j₀) ((axis₀) t) pop u large
  refine Exists.elim (spec.2.2 active mark) fun P data => ?_
  let e₁ := ((cell₀) t).prodCongr ((cell₀) t)
  refine ⟨P.submatrix e₁ e₁,?_,?_⟩
  · exact heads.pointHolds_mask x v a i t large mark active _ read _ (along_back ((cell₀) t) data.1)
  · exact @direct_fixed _ _ _ _ ((target₀).L.dim (tag₀) ((axis₀) t)) ((source₀).L.dim (a i) t)
      (n₀).place ((cell₀) t) P (heads.wireLetter x (place₀).2 (j₀) ((axis₀) t) pop u large)
      _ direct data.2

end Holant.Oracle.Modular.TerminalProjectors
