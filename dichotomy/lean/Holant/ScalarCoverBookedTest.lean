import Holant.KernelExact
import Holant.ExplicitApplication
import Holant.ScalarCoverBookedTile
import Holant.ScalarCoverNativeTest

/-! The retained test transferred to the actual local register port
order and spin numbering. It is available before the solver changes
basis to the requested packet chart. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 480000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Tour Many.Restart
  UniformNormalMenus Pauli Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed
open scoped Classical

open Pauli.Change Oracle.Chart.Weyl in
private theorem matchingPacketsTest {I Y K : Type} [DecidableEq I] [Fintype Y] [DecidableEq Y]
    [Field K] {D : I → Type} [∀ i,Fintype (D i)] {s : Finset I}
    {D₀ : Y → Type} [∀ i,Fintype (D₀ i)] {J : ↥s → Type}
    (R : Y ≃ ↥s) (read : ∀ i,D (R i).val ≃ D₀ i)
    (Q : ∀ i : s,J i → Relay.Label (D i.val) K)
    (Q₀ : ∀ i,J (R i) → Relay.Label (D₀ i) K) (reg : Slice D s → K)
    (test : Tested Q reg)
    (fit : ∀ i j,Q (R i) j =
      (Q₀ i j).submatrix ((read i).prodCongr (read i)) ((read i).prodCongr (read i))) :
    Tested Q₀ (fun a => reg (Ready.Retained.registerSource R read a)) :=
  Ready.Retained.registerSource_tested R read test (fun i j => .inr ⟨j,fit i j⟩)

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Algebra (K x) (J x)]
  {p : X → ℕ} [∀ x,CharP (J x) (p x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M N : FiniteForm.Menu} {R : FiniteForm.Menu} {period : ℕ} {positive : 0 < period}
  {model : ∀ x,EvaluationModel (G:=G x) (K:=K x) (Ω:=Ω x) (b:=b) (M:=M)
    (L:=bookPalette D b M N) (E:=bookExclusions D b M N (coverExclusions D b M N R positive)) (z x).2}
  {scan : TerminalScan (ρ:=ρ) (e:=e) (i₀:=i₀) (enc:=enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l:=l) model scan θ)

local notation "S" => (terminalData T G ρ e i₀ z)
local instance : NeZero (Fintype.card D) := ⟨Fintype.card_ne_zero⟩

variable (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc)
      (l.pull Sigma.fst) heads.P heads.guardedSlot)
  (book : ∀ x,NormalBook (model x).model)
  (choice : ∀ x,((terminalData T G ρ e i₀ z) x).C → Fin (Fintype.card D))
  (live : ∀ x c,heads.P ⟨x,c⟩ (choice x c) ≠ 0)
  (x : X)

variable (large : ∀ x,Fintype.card D < p x)
  (occupied : ∀ x v,(model x).model.scan.Selection.ketAt (heads.bookInput book x) v
    (heads.choiceLocalRow x (choice x) (live x) v) ≠ 0)
  (s : heads.BookedSector book choice live x)

local notation "input" => (heads.bookInput book)
local notation "flat" => (heads.bookInput_flat book)
local notation "lo" => (heads.choiceJointLayout joint choice live large (input) (flat) occupied x).layout

variable (v : Fin (((terminalData T G ρ e i₀ z) x).nodes.entries.length))

local notation "site₀" => ((S x).nodes.order.symm v)
local notation "u₀" => (((),(site₀)) : Unit × Fin (G x).vertices)

local notation "rr" => (heads.bookedRegisterPortOrder joint book choice live x large occupied s v)

local notation "rSpin" => (fun j => Fin ((lo).regDegree ((lo).regAddress v j).1))

variable [∀ x,CharP (Ω x) (p x)] (square : ∀ x,(Fintype.card D) ^ 2 < p x)

open Pauli.Change Oracle.Chart.Weyl
local notation "rs" => (heads.bookedRegSpin joint book choice live x large occupied s v square)

local notation "rowValue" => (heads.bookedRegisterRow joint book choice live x large occupied s v square)

abbrev bookedOldTag (j : Fin ((lo).regArity v)) := s.nativeTag (u₀) ((rr).index j)

omit [∀ x,CharP (Ω x) (p x)] in
theorem bookedOldTag_nonempty (j : Fin ((lo).regArity v)) :
    Nonempty (heads.bookedOldTag joint book choice live x large occupied s v j) :=
  s.nativeTag_nonempty (u₀) ((rr).index j)

def bookedOldPacket (j : Fin ((lo).regArity v))
    (k : heads.bookedOldTag joint book choice live x large occupied s v j) :
    Relay.Label ((rSpin) j) (Ω x) :=
  let e := ((rs) j).symm.prodCongr ((rs) j).symm
  (s.nativeLine (u₀) ((rr).index j) k).submatrix e e

local notation "old₀" => (heads.bookedOldPacket joint book choice live x large occupied s v square)

theorem bookedOldPacket_read (j : Fin ((lo).regArity v))
    (k : heads.bookedOldTag joint book choice live x large occupied s v j) :
    s.nativeLine (u₀) ((rr).index j) k =
      ((old₀) j k).submatrix (((rs) j).prodCongr ((rs) j)) (((rs) j).prodCongr ((rs) j)) := by
  ext ⟨a,b⟩ ⟨c,t⟩
  simp only [bookedOldPacket,Matrix.submatrix_apply,Equiv.prodCongr_apply,Prod.map_apply,
    Equiv.symm_apply_apply]

theorem bookedRegisterRow_tested : Tested (old₀) (rowValue) := by
  kernel_exact (apply_raw% (matchingPacketsTest (K:=Ω x)
    (D:=(model x).model.scan.Selection.Row (site₀) (s.occupation () (site₀)).val)
    (s:=retained s.occupation (u₀)) (D₀:=(rSpin)) (J:=s.nativeTag (u₀)) (rr).index (rs))
    (s.nativeLine (u₀)) (old₀) ((model x).model.place.reduce ∘ s.entries.reg (u₀))
    (s.register_tested (u₀))
    (heads.bookedOldPacket_read joint book choice live x large occupied s v square))

end Holant.Oracle.Modular.TerminalProjectors
