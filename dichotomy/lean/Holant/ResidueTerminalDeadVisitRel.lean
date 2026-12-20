import Holant.ResidueTerminalPhysicalRequestLive
import Holant.ClassicalRouteNamedVisitKey
import Holant.ResidueTerminalVisitCompiled
import Holant.ResidueTerminalPhysicalLiveMatch
import Holant.ResidueTerminalVisitLabelsPhysical

/-! Specialize the independent-port live comparison to a physical
route request from the same terminal book. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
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

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M)
    (L := UniformNormalMenus.bookPalette D b M N) (E := UniformNormalMenus.bookExclusions D b M N E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)
  (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst)
    heads.P heads.guardedSlot)
  (book : ∀ x,UniformNormalMenus.NormalBook (model x).model)

set_option maxHeartbeats 1050000 in
omit [(x : X) → Fintype (J x)] in
/-- A zero physical row and its actual compiled query are both absent,
independently of the endpoint comparison relation. -/
theorem physical_dead_visit_rel (x : X) (v : Fin (G x).vertices)
    (a : (model x).model.scan.Selection.LabelsAt v)
    (i j : (model x).model.scan.Selection.Positions v) (different : i ≠ j)
    (H : Pauli.Physical _)
    (pure : Data.TerminalAlphabet.VisitRequest S d d → Prop)
    (selected : ∀ q : heads.VisitPure (heads.visitCompressedLive joint) pure,
      Key d (Fintype.card (D × D)) (J q.val.origin))
    (dead : (model x).model.scan.Selection.ketAt
      ((model x).model.scan.r.updated (model x).model.scan.adjusted (book x).original) v a = 0)
    (rel : Key d (Fintype.card (D × D)) ℂ → Key d (Fintype.card (D × D)) (J x) → Prop) :
    let W := (model x).model.scan.Selection
    let hf := (model x).model.scan.flat (book x).original
    let u := W.point v a i
    let start : W.Formal := ⟨⟨v,i.1⟩,i.2⟩
    let finish := W.oppositeFormal (fun _ => rfl) ⟨⟨v,j.1⟩,j.2⟩
    let visit : Pauli.Sites.Selection.NumberedVisit W (fun _ => rfl) start finish :=
      ⟨v,i,j,different,rfl,rfl⟩
    Option.Rel rel ((visit.named (heads.routeBlockNames x) H hf).key a)
      (heads.visitCompiled (heads.visitCompressedLive joint) pure selected (heads.physicalVisitRequest x u a j)) := by
  dsimp only
  have physical := Pauli.Sites.Selection.NumberedVisit.named_key_dead (he := fun _ => rfl) (heads.routeBlockNames x) H
    ((model x).model.scan.flat (book x).original) v i j different a dead
  have noLive : ¬heads.visitCompressedLive joint
      (heads.physicalVisitRequest x ((model x).model.scan.Selection.point v a i) a j) := by
    intro live
    exact ((heads.physicalVisitRequest_live_iff joint book x
      ((model x).model.scan.Selection.point v a i) a j).mp live) dead
  have absent : ¬heads.visitOccupied (heads.visitCompressedLive joint)
      (heads.physicalVisitRequest x ((model x).model.scan.Selection.point v a i) a j) :=
    fun h => noLive h.2
  rw [physical,heads.visit_compiled_absent (heads.visitCompressedLive joint) pure selected _ absent]
  exact Option.Rel.none

end Holant.Oracle.Modular.TerminalProjectors
