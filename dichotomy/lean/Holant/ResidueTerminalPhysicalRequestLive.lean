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

private theorem transferRow {I : Type} {A B : I → Type} (E : ∀ v,A v → B v)
    (live : ∀ v,A v → Prop) {v w : I} (h : v = w) (a : A w) :
    ∃ b : A v,E v b = (h.symm ▸ E w a : B v) ∧ (live v b ↔ live w a) := by
  subst w
  exact ⟨a,rfl,Iff.rfl⟩

omit [(x : X) → Fintype (J x)] in
theorem physicalVisitRequest_live_iff (x : X) (u : (model x).model.scan.Selection.Point)
    (a : (model x).model.scan.Selection.LabelsAt u.1.1)
    (j : (model x).model.scan.Selection.Positions u.1.1) :
    heads.visitCompressedLive joint (heads.physicalVisitRequest x u a j) ↔
      (model x).model.scan.Selection.ketAt
        ((model x).model.scan.r.updated (model x).model.scan.adjusted (book x).original) u.1.1 a ≠ 0 := by
  let q := heads.physicalVisitRequest x u a j
  have site : ((S x).formalIncidence q.start).1 = u.1.1 :=
    congrArg Sigma.fst (routeFormalEnd_incidence (model := model) x ⟨u.1,u.2.2⟩)
  obtain ⟨row,labels,compare⟩ := transferRow
    (A := (model x).model.scan.Selection.LabelsAt)
    (B := fun v => (S x).I v → Fin d) (fun v t => (heads.localLabels x v t).val)
    (fun v t => (model x).model.scan.Selection.ketAt
      ((model x).model.scan.r.updated (model x).model.scan.adjusted (book x).original) v t ≠ 0)
    site a
  exact (heads.visit_compressed_live_iff_physical joint book q row labels).trans compare

end Holant.Oracle.Modular.TerminalProjectors
