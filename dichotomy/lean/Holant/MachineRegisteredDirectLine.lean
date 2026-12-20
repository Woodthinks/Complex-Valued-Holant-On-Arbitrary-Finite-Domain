import Holant.ResidueTerminalScalar
import Holant.ResidueTerminalRouteModels
import Holant.ResidueTerminalLineAlphabet
import Holant.ClassicalTerminalPacketHistory
import Holant.ClassicalTerminalIdentityLines
import Holant.ClassicalFiniteRetained

/-! Direct physical line names at a selected terminal head. A reached
axis contributes its actual packet from the normal model. Every other
slot contributes the identity of the current block. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section

namespace Holant.Channel.Filtration.Data.TerminalLineAlphabet
open Matrix
variable {X D : Type} [Fintype D] {S : X → Data D}
  {K : X → Type} [∀ x,Field (K x)] {d a : ℕ}
  (P : ∀ q : HeadRequest S,Fin d → Matrix D D (K q.1))
  (lineCount : ∀ x,(S x).C → Fin a → Fin d → ℕ)
  (x : X) (k : (S x).C × Fin a)

abbrev BlockLetter := Fin (TerminalAlphabet.labels P ⟨x,k.1⟩).length

abbrev LineName := Σ i : BlockLetter P x k,
  Fin (lineCount x k.1 k.2 (TerminalAlphabet.select P ⟨x,k.1⟩ i))

end Holant.Channel.Filtration.Data.TerminalLineAlphabet

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Many.Restart Pauli Pauli.Sites.Selection
open scoped Classical
attribute [local instance] ClassicalSum.tupleSort ClassicalSum.Family.tupleEq

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}
  {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M)
    (L := L) (E := E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D

def PointMarked (q : Data.HeadRequest S) (s j : Fin d) : Prop :=
  ∃ h : heads.P q j ≠ 0,∃ i : (terminalHead model q).U.L.I,
    slotNumber (model := model) q i = s ∧
      (terminalHead model q).U.Marked (heads.tag q ⟨j,h⟩) i ∧
    (model q.1).model.scan.Selection.hit
      ((model q.1).model.scan.r.updated (model q.1).model.scan.adjusted (model q.1).model.phase)
      ⟨headAt (Many.ends (G q.1)) q.2,heads.tag q ⟨j,h⟩,i⟩

def pointHead (q : Data.HeadRequest S) (s j : Fin d) (h : heads.PointMarked q s j) :
    (model q.1).model.scan.Selection.MarkedHead :=
  ⟨headAt (Many.ends (G q.1)) q.2,
    ⟨⟨heads.tag q ⟨j,h.choose⟩,h.choose_spec.choose⟩,h.choose_spec.choose_spec.2.1⟩⟩

def pointBasis (x : X) (c : (S x).C) (s j : Fin d) (h : heads.PointMarked ⟨x,c⟩ s j) :=
  let p := heads.pointHead ⟨x,c⟩ s j h
  Pauli.Sites.Selection.packets (model x).model.placement.charts p.1
    p.2.val.1 p.2.val.2 p.2.property

def pointCount (x : X) (c : (S x).C) (s j : Fin d) : ℕ :=
  if h : heads.PointMarked ⟨x,c⟩ s j then (heads.pointBasis x c s j h).n else 1

omit [∀ x,Fintype (J x)] in
theorem pointCount_marked (x : X) (c : (S x).C) (s j : Fin d)
    (h : heads.PointMarked ⟨x,c⟩ s j) :
    heads.pointCount x c s j = (heads.pointBasis x c s j h).n := by
  rw [pointCount,dite_eq_left h]

omit [∀ x,Fintype (J x)] in
theorem pointCount_unmarked (x : X) (c : (S x).C) (s j : Fin d)
    (h : ¬ heads.PointMarked ⟨x,c⟩ s j) : heads.pointCount x c s j = 1 := by
  rw [pointCount,dite_eq_right h]

def directLine (x : X) (k : (S x).C × Fin d)
    (z₀ : Data.TerminalLineAlphabet.LineName heads.P heads.pointCount x k) : Channel.Op (D × D) :=
  let j := Data.TerminalAlphabet.select heads.P ⟨x,k.1⟩ z₀.1
  if h : heads.PointMarked ⟨x,k.1⟩ k.2 j then
    (model x).model.scan.Selection.headPacketLine
      (Pauli.Sites.Selection.packets (model x).model.placement.charts)
      (heads.pointHead ⟨x,k.1⟩ k.2 j h)
      (Fin.cast (heads.pointCount_marked x k.1 k.2 j h) z₀.2)
  else Display.Code.matrixIdentity (E := (terminalHead model ⟨x,k.1⟩).U.E)
    (heads.selectedTag ⟨x,k.1⟩ z₀.1)

def DirectCodes (x : X) : Prop :=
  ∀ k : (S x).C × Fin d,Display.Code (model x).model.restart.pool
    (Pauli.Physical.matrices ((model x).model.restart.sites.position (headAt (Many.ends (G x)) k.1)))
    (heads.directLine x k)

end Holant.Oracle.Modular.TerminalProjectors
