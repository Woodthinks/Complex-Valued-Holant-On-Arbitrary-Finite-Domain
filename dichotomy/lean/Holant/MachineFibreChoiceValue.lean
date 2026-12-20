import Holant.ResidueTerminalChoiceBranch
import Holant.MachineRegisteredDirectMarginal

/-! Choice weights in the same numbering as the line panel. Only the
occupied choices need a physical packet and a scalar comparison. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Tour Oracle.Transfer Many.Restart Pauli
open scoped Classical
attribute [local instance] ClassicalSum.tupleSort ClassicalSum.Family.tupleEq

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,DecidableEq (J x)] [∀ x,Algebra (K x) (J x)]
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

variable {w : ℕ} (bound : (Fintype.card D) ≤ w)
  (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc)
    (l.pull Sigma.fst) heads.P heads.guardedSlot)
local instance : NeZero d := ⟨Fintype.card_ne_zero⟩

local notation "Q" => Data.TerminalAlphabet.Queries heads.P bound
local notation "code" => Data.TerminalAlphabet.choiceCode (enc := enc) heads.P bound

def choiceValue (q : Q) : J q.1 :=
  (S q.1).terminalSectorValue (algebraMap (K q.1) (J q.1))
    (fun c => joint.sectors.U ⟨q.1,c⟩) (fun c => joint.sectors.V ⟨q.1,c⟩)
    (Data.TerminalAlphabet.chosen heads.P bound q)

omit [∀ x,Fintype (J x)] [∀ x,DecidableEq (J x)] in
theorem choiceValue_dead (q : Q) (dead : ¬heads.choiceOccupied bound joint q) :
    heads.choiceValue bound joint q = 0 := by
  let up : Data.HeadRequest (S ∘ (Sigma.fst : Q → X)) → Data.HeadRequest S := fun v => ⟨v.1.1,v.2⟩
  exact @Data.terminalSectorValue_zero_of_dead_choice Q D _ code (S ∘ (Sigma.fst : Q → X)) (fun q => J q.1)
    (fun _ => inferInstance) (fun q => inferInstanceAs (Algebra (K q.1) (J q.1)))
    (l.pull (Sigma.fst : Q → X)) d (fun v => heads.P (up v)) (joint.sectors.read up (heads.choiceFrameAccess bound))
    (Data.TerminalAlphabet.chosen heads.P bound) q dead

omit [∀ x,Fintype (J x)] [∀ x,DecidableEq (J x)] in
theorem chosen_pointCount_positive (q : Q) (k : (S q.1).C × Fin d) :
    0 < heads.pointCount q.1 k.1 k.2 (Data.TerminalAlphabet.chosen heads.P bound q k.1) :=
  heads.pointCount_positive _ _ _ _

end Holant.Oracle.Modular.TerminalProjectors
