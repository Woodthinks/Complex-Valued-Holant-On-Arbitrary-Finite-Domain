import Holant.MachineRegisteredPointPermutation
import Holant.ResidueTerminalChoiceMate
import Holant.ClassicalRegisteredVisits
import Holant.ResidueTerminalRouteTables

/-! The incidence row chosen by a physical block assignment. Transport
to the numbered source incidence commutes with reading the labels. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 460000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Many.Restart Pauli Pauli.Sites.Selection
open scoped Classical MatrixOrder ComplexOrder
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




open Oracle.Tour
variable (x : X) {w : ℕ} (bound : Fintype.card D ≤ w)
local notation "W₀" => (model x).model.scan.Selection

def trialLabels (q : heads.PointBlocks x) : (model x).model.scan.Selection.IncidenceLabels :=
  fun p => heads.choiceLocalRow x (Data.TerminalAlphabet.chosen heads.P bound ⟨x,q⟩)
    (Data.TerminalAlphabet.chosen_live heads.P bound ⟨x,q⟩) p.1 p.2


def trialVisitLabels (s : End ((S x).formalSize d)) (v : Fin (G x).vertices)
    (hs : ((S x).formalIncidence s).1 = v) (a : (W₀).LabelsAt v) :
    (S x).I (((S x).formalIncidence s).1) → Fin d :=
  hs.symm ▸ (heads.localLabels x v a).val

omit [(x : X) → Fintype (J x)] in
theorem trial_visit_labels (s : End ((S x).formalSize d)) (v : Fin (G x).vertices)
    (hs : ((S x).formalIncidence s).1 = v) (q : heads.PointBlocks x) :
    heads.trialVisitLabels x s v hs (fun i => heads.trialLabels x bound q ⟨v,i⟩) =
      Data.TerminalAlphabet.visitLabels heads.P bound x s q := by
  subst v
  funext i
  exact heads.choiceLocalRow_number x (Data.TerminalAlphabet.chosen heads.P bound ⟨x,q⟩)
    (Data.TerminalAlphabet.chosen_live heads.P bound ⟨x,q⟩) _ i

omit [(x : X) → Fintype (J x)] in
theorem trial_anchor_label (s : (W₀).Formal) (q : heads.PointBlocks x) :
    heads.routeBlockNames x s (heads.trialLabels x bound q s.1) =
      Data.TerminalAlphabet.selected heads.P (h := bound) x q
        ((S x).formalWire (routeFormalEnd (model := model) x s)) := by
  rw [routeFormalEnd_wire]
  exact heads.choiceLocalRow_number x (Data.TerminalAlphabet.chosen heads.P bound ⟨x,q⟩)
    (Data.TerminalAlphabet.chosen_live heads.P bound ⟨x,q⟩) s.1.1 s.1.2

end Holant.Oracle.Modular.TerminalProjectors
