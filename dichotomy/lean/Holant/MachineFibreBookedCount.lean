import Holant.ResidueTerminalVisitNumericalBond
import Holant.MachineFibrePointCount
import Holant.MachineFibreBookedGeometry
import Holant.ResidueTerminalActualBond
import Holant.ClassicalBranchScale

/-! The numerical visit tests recover the registered slots of the booked
model. Nonzero local rescalings preserve the seeds and every link. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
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
  [∀ x,Field (J x)] [∀ x,Algebra (K x) (J x)]
  {p : X → ℕ} [∀ x,CharP (Ω x) (p x)] [∀ x,CharP (J x) (p x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M N R : FiniteForm.Menu} {period : ℕ} {positive : 0 < period}

local notation "S" => (terminalData T G ρ e i₀ z)
local instance bookedCountAlgebra (x : X) : Algebra (S x).K (J x) :=
  inferInstanceAs (Algebra (K x) (J x))
local notation "d" => Fintype.card D

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M) (L := UniformNormalMenus.bookPalette D b M N)
    (E := UniformNormalMenus.bookExclusions D b M N (UniformNormalMenus.coverExclusions D b M N R positive)) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)
  (joint : Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst) heads.P heads.guardedSlot)

open Oracle.Transfer UniformNormalMenus

variable (book : ∀ x,NormalBook (model x).model)
local instance : NeZero d := ⟨Fintype.card_ne_zero⟩

local notation "source₀" => (heads.visitCompressedLive joint)
local notation "bond₀" => (heads.visitNumericalBond joint)



theorem booked_bond (large : ∀ x,d ^ 2 < p x) : heads.BookedBondMatch joint book :=
  fun x u a c ready t => heads.physicalVisitRequest_bond_match joint book x u a c ready t (large x)

include book in
include book in
theorem booked_reach (large : ∀ x,d ^ 2 < p x) :
    (∀ x u,heads.pointFreeSeed source₀ bond₀ x (heads.encodePoint x u) ↔
      (model x).model.scan.Selection.starts ((model x).model.scan.r.updated (model x).model.scan.adjusted (model x).model.phase) u) ∧
    (∀ x u v,heads.pointStep source₀ bond₀ x (heads.encodePoint x u) (heads.encodePoint x v) ↔
      (model x).model.scan.Selection.link ((model x).model.scan.r.updated (model x).model.scan.adjusted (model x).model.phase) u v) :=
  heads.booked_reach_of_geometry joint book (heads.booked_bond joint book large)

include joint book in
theorem booked_pointMarked_read (large : ∀ x,d ^ 2 < p x)
    (data : Data.InputData enc S) (ops : l.RingOps false (fun _ => True) enc)
    (extension : Extension.Indexed enc (Data.order S) l) {m : ℕ}
    (arity : ∀ x v,Fintype.card ((S x).I v) ≤ m)
    (t j : Fin d) :
    Tests ((Data.wireIndex S).inspect enc) (fun q => heads.PointMarked q t j) := by
  obtain ⟨start,edge⟩ := heads.booked_reach joint book large
  exact heads.pointMarked_read source₀ bond₀ data ops arity
    (heads.visit_compressed_live_read joint data extension arity)
    (heads.visit_numerical_bond_read joint data ops extension arity) start edge
    (Sigma.fst : Data.HeadRequest S → X) Sigma.snd (fun _ => t)
    (Data.wireIndex S).origin (Data.wireIndex S).element (.const _ t.val) j

include joint book in
theorem booked_pointCount_read (large : ∀ x,d ^ 2 < p x)
    (data : Data.InputData enc S) (ops : l.RingOps false (fun _ => True) enc)
    (extension : Extension.Indexed enc (Data.order S) l) {m : ℕ}
    (arity : ∀ x v,Fintype.card ((S x).I v) ≤ m)
    {Y : Type} {code : Y → Word} (r : Y → X) (k : ∀ y,(S (r y)).C × Fin d)
    (hr : Computes code (fun y => enc (r y)))
    (hk : Read code (fun y => Data.TerminalLineAlphabet.registerBook («S» := S) (a := d) (r y)) k)
    (j : Fin d) :
    Counts code (fun y => heads.pointCount (r y) (k y).1 (k y).2 j) := by
  obtain ⟨start,edge⟩ := heads.booked_reach joint book large
  exact heads.pointCount_read joint large source₀ bond₀ data ops arity
    (heads.visit_compressed_live_read joint data extension arity)
    (heads.visit_numerical_bond_read joint data ops extension arity) start edge r k hr hk j

end Holant.Oracle.Modular.TerminalProjectors
