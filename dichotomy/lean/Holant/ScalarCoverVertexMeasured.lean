import Holant.ScalarCoverPointRead
import Holant.MachineRegisteredAxisLabel
import Holant.MachineFibreShapePacket

/-! The complete datum of a registered line as recovered by the
algorithm at an original head, including the order of the actual slots. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1700000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Tour Many.Restart
  UniformNormalMenus Pauli Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  {p : X → ℕ} [∀ x,CharP (J x) (p x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M N R : FiniteForm.Menu} {period : ℕ} {positive : 0 < period}
  {model : ∀ x,EvaluationModel (G:=G x) (K:=K x) (Ω:=Ω x) (b:=b) (M:=M)
    (L:=bookPalette D b M N) (E:=bookExclusions D b M N (coverExclusions D b M N R positive)) (z x).2}
  {scan : TerminalScan (ρ:=ρ) (e:=e) (i₀:=i₀) (enc:=enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l:=l) model scan θ)

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D
local instance : NeZero (Fintype.card D) := ⟨Fintype.card_ne_zero⟩

variable (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc)
      (l.pull Sigma.fst) heads.P heads.guardedSlot)
  (x : X)
  (pop : ∀ c,0 < (Data.TerminalAlphabet.labels heads.P ⟨x,c⟩).length)
  (u : heads.PointLines x)

open Oracle.Chart.JointFrame

def MeasuredLetter (k : (S x).C × Fin d) (j : Cut.Used (heads.P ⟨x,k.1⟩))
    {m : ℕ} (R : Relay.Label (Fin m) (Ω x)) : Prop :=
  ∃ Q : Relay.Label D (J x),heads.pointHolds ⟨x,k.1⟩ k.2 j
      (heads.axisLabel x pop u k j.val) Q ∧
    ∃ e₁ : Fin m ≃ ShapeLetter (joint.selectedShape ⟨x,k.1⟩ j.val j.property) k.2,
      (∀ y,(e₁ y).val = y.val) ∧
      R = ((joint.selectedPacket ⟨x,k.1⟩ j.val j.property k.2 Q).submatrix
        (e₁.prodCongr e₁) (e₁.prodCongr e₁)).map (θ x).toRingHom

def MeasuredAt (choice : (S x).C → Fin d) (live : ∀ c,heads.P ⟨x,c⟩ (choice c) ≠ 0)
    (k : (S x).C × Fin d) {m : ℕ} (R : Relay.Label (Fin m) (Ω x)) : Prop :=
  heads.MeasuredLetter joint x pop u k ⟨choice k.1,live k.1⟩ R

end Holant.Oracle.Modular.TerminalProjectors
