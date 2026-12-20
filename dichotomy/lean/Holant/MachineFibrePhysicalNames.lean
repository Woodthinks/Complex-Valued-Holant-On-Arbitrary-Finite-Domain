import Holant.MachineFibreChosenVisit
import Holant.ResidueTerminalChoiceMate
import Holant.ResidueTerminalVisitLabelsPhysical

/-! The full row of local sector names is recovered from a single global choice. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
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
local notation "code" => Data.TerminalAlphabet.visitRequestCode («S» := S) (a := d) (b := d) enc


variable (x : X) (choice : ((terminalData T G ρ e i₀ z) x).C → Fin (Fintype.card D))
local notation "ends" => Data.FormalEnd (S x) d
local notation "num" => Pauli.Sites.Selection.matrixAlphabet D
local instance : NeZero d := ⟨Fintype.card_ne_zero⟩

local notation "W" => (model x).model.scan.Selection
local notation "pos" => (fun v (a : (W).Positions v) =>
  routeFormalEnd (model := model) x ⟨⟨v,a.1⟩,a.2⟩)
variable (live : ∀ w,heads.P ⟨x,w⟩ (choice w) ≠ 0)

private theorem physical_row_transport {V : Type} {I : V → Type} {u v : V} (eq : u = v)
    {E : Type} (row : ∀ v,I v → E) (a : I v → E) (read : row v = a) :
    row u = (eq.symm ▸ a : I u → E) := by
  subst u
  exact read

omit [(x : X) → Fintype (J x)] in
theorem chosen_physical_labels (s t : ends) :
    let request := heads.chosenVisit x choice s t
    let u := ((S x).formalIncidence s).1
    (heads.visitPhysicalRows request (heads.choiceLocalRow x choice live u)).val = request.labels :=
  funext (heads.choiceLocalRow_number x choice live _)

omit [(x : X) → Fintype (J x)] in
theorem chosen_physical_request (v : Fin (G x).vertices) (a j : (W).Positions v)
    (s t : ends) (enter : s = pos v a) (exit : formalFlip t = pos v j) :
    let row := heads.choiceLocalRow x choice live v
    heads.chosenVisit x choice s t =
      heads.physicalVisitRequest x ((W).point v row a) row j := by
  have finish : t = formalFlip (pos v j) :=
    (Pairing.flip_flip _).symm.trans (congrArg formalFlip exit)
  subst s
  subst t
  let row := heads.choiceLocalRow x choice live v
  have eq : ((S x).formalIncidence (pos v a)).1 = v :=
    congrArg Sigma.fst (routeFormalEnd_incidence (model := model) x ⟨⟨v,a.1⟩,a.2⟩)
  exact congrArg (fun labels => (⟨x,pos v a,formalFlip (pos v j),labels⟩ : Q))
    (physical_row_transport (I := (S x).I) eq (fun u i => choice ((S x).pin ⟨u,i⟩).1)
      (heads.localLabels x v row).val (funext (heads.choiceLocalRow_number x choice live v)).symm)

end Holant.Oracle.Modular.TerminalProjectors
