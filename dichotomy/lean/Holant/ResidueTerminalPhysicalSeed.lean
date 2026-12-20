import Holant.ResidueTerminalVisitPhysicalActive
import Holant.ClassicalRouteSeedPoint

/-! Rewrite the executable propagation source using the actual local
sector rows of the physical selection. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Channel.Filtration.Data Oracle.Chart
  Oracle.Tour Many.Restart Pauli Pauli.Sites.Selection
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Holant.Alphabet D} {T : Integral.Model F} {G : X → Instance F}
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
/-- A source test ranges over exactly the physical sector rows, since
all other rows give a zero compressed tensor. -/
theorem point_seed_physical_rows
    (joint : JointFrame.Aligned d ((Data.wireIndex S).inspect enc) (l.pull Sigma.fst)
      heads.P heads.guardedSlot) (bond : Q → Prop) (x : X)
    (p : Data.TerminalPoint S d d x) :
    heads.pointFreeSeed (heads.visitCompressedLive joint) bond x p ↔
      heads.pointPresent x p ∧
      ∃ a : (model x).model.scan.Selection.LabelsAt (((S x).formalIncidence p.1).1),
        let labels := (heads.localLabels x (((S x).formalIncidence p.1).1) a).val
        let base : Q := ⟨x,p.1,p.1,labels⟩
        visitSource base = p.2 ∧ heads.visitCompressedLive joint base ∧
          ∀ t : End ((S x).formalSize d),
            let request : Q := ⟨x,p.1,formalFlip t,labels⟩
            (S x).formalVisit request.start request.finish →
              ¬(heads.visitPortSectorsLive request ∧ heads.visitActive request ∧ bond request) := by
  constructor
  · rintro ⟨present,labels,source,live,free⟩
    let base : Q := ⟨x,p.1,p.1,labels⟩
    obtain ⟨a,eq⟩ := heads.visit_compressed_physical_row joint base live
    refine ⟨present,a,?_⟩
    change (heads.localLabels x (((S x).formalIncidence p.1).1) a).val = labels at eq
    rw [eq]
    exact ⟨source,live,free⟩
  · rintro ⟨present,a,source,live,free⟩
    exact ⟨present,(heads.localLabels x (((S x).formalIncidence p.1).1) a).val,
      source,live,free⟩

end Holant.Oracle.Modular.TerminalProjectors
