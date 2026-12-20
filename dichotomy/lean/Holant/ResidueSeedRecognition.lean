import Holant.ResidueSeedReadout
import Holant.MachineFibreSeedRows

/-! Recognition on the actual assignment returned by the search. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel Channel.Filtration Channel.Filtration.Physical
  Oracle.Chart Oracle.Chart.Transfer Oracle.Chart.JointFrame Oracle.Chart.Weyl Oracle.Tour Oracle.Book
  Descent Many.Restart Pauli Pauli.Sites.Selection Change
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  {p : X → ℕ} [∀ x,CharP (Ω x) (p x)] [∀ x,CharP (J x) (p x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M N R : FiniteForm.Menu} {period : ℕ} {positive : 0 < period}

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M) (L := UniformNormalMenus.bookPalette D b M N)
    (E := UniformNormalMenus.bookExclusions D b M N (UniformNormalMenus.coverExclusions D b M N R positive)) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)
  (joint : Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst) heads.P heads.guardedSlot)

open Oracle.Transfer UniformNormalMenus

variable (book : ∀ x,NormalBook (model x).model)
variable [∀ x,IsAlgClosed (Ω x)]
  {J₀ : X → Type} [∀ x,Field (J₀ x)] [∀ x,Fintype (J₀ x)]
  [∀ x,Algebra (K x) (J₀ x)] [∀ x,Algebra (J₀ x) (J x)]
  [∀ x,IsScalarTower (K x) (J₀ x) (J x)] [∀ x,Algebra (J₀ x) (Ω x)]
  (deg : ∀ x,((Fintype.card D) ^ 2).factorial ∣ Module.finrank (J₀ x) (J x))
  (fixed : joint.FixedOver (fun w => Fintype.card (J₀ w.1)))

include book deg fixed in
set_option maxHeartbeats 900000 in
theorem seed_recognition (large : ∀ x,d ^ 2 < p x) (small : ∀ x,d < p x) :
    heads.SeedRecognition joint small := by
  apply heads.seed_recognition_of_rows joint book small large
  intro t first q a labels live i start R₀ hf M₀
  exact SeedBranch.native_readout heads joint t first q book a labels large small live
    deg fixed i start R₀ hf M₀

end Holant.Oracle.Modular.TerminalProjectors
