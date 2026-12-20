import Holant.ResidueTerminalVisitLive
import Holant.MachineFibreChosenVisit
import Holant.ResidueTerminalChoiceBranch

/-! A representative may choose endpoints in other sectors. Each
selected live row still has the two required slot projectors, with
its own labels. -/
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

variable (live bond : (Data.TerminalAlphabet.VisitRequest (terminalData T G ρ e i₀ z) (Fintype.card D) (Fintype.card D)) → Prop)
local notation "guide" => (heads.pointGuide live bond x)

omit [(x : X) → Fintype (J x)] in
theorem chosen_visit_active (s t : ends)
    (move : ∃ u v,(guide).go u = some v ∧ u.1 = s ∧ v.1 = t)
    (chosen : ∀ c,heads.P ⟨x,c⟩ (choice c) ≠ 0) :
    heads.visitActive (heads.chosenVisit x choice s t) := by
  obtain ⟨u,v,step,rfl,rfl⟩ := move
  have rule := (heads.point_representative live bond x).1 _ _ step
  obtain ⟨source,target,a,h₀,_⟩ := rule
  have h : (S x).formalVisit u.1 v.1 := by
    change (S x).formalVisit u.1 (Pairing.flip (Pairing.flip v.1)) at h₀
    rwa [Pairing.flip_flip] at h₀
  refine ⟨h,?_,?_⟩
  · rw [heads.chosenVisit_source]
    exact heads.chosen_slot_present x choice u.1 u.1 rfl u.2 source chosen
  · rw [heads.chosenVisit_target x choice _ _ h]
    exact heads.chosen_slot_present x choice (formalFlip v.1) v.1 rfl v.2 target chosen

variable {w : ℕ} (bound : (Fintype.card D) ≤ w)
  (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc)
    (l.pull Sigma.fst) heads.P heads.guardedSlot)
  [∀ x,DecidableEq (J x)]
local notation "A" => {q : Data.TerminalAlphabet.Queries heads.P bound // heads.choiceOccupied bound joint q}

omit [(x : X) → Fintype (J x)] [(x : X) → DecidableEq (J x)] in
theorem chosen_visit_live (q : A) (s t : Data.FormalEnd (S q.val.1) d) :
    heads.visitCompressedLive joint
      (heads.chosenVisit q.val.1 (Data.TerminalAlphabet.chosen heads.P bound q.val) s t) := by
  exact q.property (((S q.val.1).formalIncidence s).1)

end Holant.Oracle.Modular.TerminalProjectors
