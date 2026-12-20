import Holant.MachineFibreChosenVisit
import Holant.ResidueTerminalPhysicalBond

/-! The converse uses the actual source row, with the target
presented in the opposite orientation. -/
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
variable (f : ∀ v,Change.Config (Pauli.Local (ports (G x)) (fun _ => D) v) → ℂ)
  (flat : (model x).model.scan.Selection.Flat f)


variable (live bond : (Data.TerminalAlphabet.VisitRequest (terminalData T G ρ e i₀ z) (Fintype.card D) (Fintype.card D)) → Prop)

local notation "req" => (heads.chosenVisit x choice)

omit [(x : X) → Fintype (J x)] in
theorem chosen_edge_of_bond
    (pair : ∀ u v : (W).Point,
      heads.pointLocalBond live bond x (heads.encodePoint x u) (heads.encodePoint x v) ↔
      (W).localBond f u v)
    (chosen : ∀ c,heads.P ⟨x,c⟩ (choice c) ≠ 0)
    (s t : ends) (active : heads.visitOccupied live (req s t))
    (h : bond (req s t)) :
    heads.choiceEdge x choice f s (formalFlip t) := by
  apply (heads.choiceEdge_iff_pointLocalBond x choice f pair s (formalFlip t)).mpr
  have hlocal : (S x).formalVisit s t := active.1.1
  have source : heads.pointPresent x (heads.choicePoint x choice s) := by
    refine ⟨chosen _,?_⟩
    have src := active.1.2.1
    rw [heads.chosenVisit_source] at src
    exact src
  have target : heads.pointPresent x (heads.choicePoint x choice t) := by
    refine ⟨chosen _,?_⟩
    have dst := active.1.2.2
    rw [heads.chosenVisit_target x choice _ _ hlocal] at dst
    exact dst
  have flip : heads.pointPresent x (heads.choicePoint x choice (formalFlip t)) :=
    ⟨chosen _,heads.chosen_slot_present x choice t (formalFlip t) rfl _ target chosen⟩
  refine ⟨source,flip,(req s t).labels,?_⟩
  change (S x).formalVisit s (Pairing.flip (Pairing.flip t)) ∧ _
  simp only [choicePoint,show formalFlip (formalFlip t) = t from Pairing.flip_flip t,Pairing.flip_flip]
  exact ⟨hlocal,heads.chosenVisit_source x choice s t,heads.chosenVisit_target x choice s t hlocal,active.2,h⟩

end Holant.Oracle.Modular.TerminalProjectors
