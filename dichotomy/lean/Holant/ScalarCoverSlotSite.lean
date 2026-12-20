import Holant.ScalarCoverSlotLocal
import Holant.ScalarCoverSiteGauge

/-! A local gauge records a single head change of basis.
Its stack can be recovered by multiplying the measured readback
by the old embedding, without choosing a projective scalar. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Tour Many.Restart
  Pauli Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Algebra (K x) (J x)]
  {p : X → ℕ} [∀ x,CharP (J x) (p x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}
  {model : ∀ x,EvaluationModel (G:=G x) (K:=K x) (Ω:=Ω x) (b:=b) (M:=M)
    (L:=L) (E:=E) (z x).2}
  {scan : TerminalScan (ρ:=ρ) (e:=e) (i₀:=i₀) (enc:=enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l:=l) model scan θ)

local notation "d" => Fintype.card D
local instance : NeZero (Fintype.card D) := ⟨Fintype.card_ne_zero⟩

variable (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc)
      (l.pull Sigma.fst) heads.P heads.guardedSlot)
  (choice : ∀ x,((terminalData T G ρ e i₀ z) x).C → Fin (Fintype.card D))
  (live : ∀ x c,heads.P ⟨x,c⟩ (choice x c) ≠ 0)
  (x : X)

local notation "pin" => Many.ends (G x)
local notation "W" => (model x).model.scan.Selection
local notation "B" => (model x).model.placement.viewed

variable (v : Fin (G x).vertices)

open Channel.Filtration.Physical Channel.Filtration.Controlled Channel.Filtration.ReplayOp
open Channel Oracle.Chart.JointFrame Oracle.Chart.Weyl Descent Pauli.Slot.Array Change
variable [∀ u,CharP (Ω u) (p u)] (a : ((model x).model.scan.Selection).LabelsAt v) (square : (Fintype.card D)^2 < p x)
local notation "row₀" => ((W).Row v a)

variable (H L₁ : ∀ i : (model x).model.scan.Selection.Positions v,
  Matrix (((model x).model.scan.Selection).Row v a i)
    (((model x).model.scan.Selection).Row v a i) (Ω x))

omit [Fintype D] [DecidableEq D] [Nonempty D] in
private theorem slot_back_inverse {A Z K : Type} [Field K] [Fintype A] [Fintype Z]
    [DecidableEq A] (U : Matrix (Z × Z) (A × A) K) (V C : Matrix (A × A) (Z × Z) K)
    (M : Matrix (A × A) (A × A) K) (inv : V * U = 1) (back : C = M * V) :
    C * U = M := by
  rw [back,Matrix.mul_assoc,inv,Matrix.mul_one]

omit [Fintype D] [DecidableEq D] [Nonempty D] in
private theorem slot_array_of_back {A Z K : Type} [Field K] [Fintype A] [Fintype Z]
    [DecidableEq A] {m : ℕ} (H L : Matrix A A K) (e : A ≃ Fin m) (side : Bool)
    (table : ℕ × ℕ → ℕ × ℕ → K) (num : A → ℕ) (ordinal : ∀ y,(e y).val = num y)
    (U : Matrix (Z × Z) (A × A) K) (V C : Matrix (A × A) (Z × Z) K)
    (inv : V * U = 1)
    (back : C = stack (if side then Lᵀ else H) (if side then Hᵀ else L) * V)
    (hit : ∀ r s : A × A,table (num r.1,num r.2) (num s.1,num s.2) = (C * U) r s) :
    let X := H.submatrix e.symm e.symm
    let Y := L.submatrix e.symm e.symm
    (if side then stack Yᵀ Xᵀ else stack X Y) =
      Matrix.of (fun i j => table (i.1.val,i.2.val) (j.1.val,j.2.val)) := by
  refine slotArray_transport H L e side table ?_
  intro r s
  rw [ordinal,ordinal,ordinal,ordinal]
  exact (hit r s).trans (congrArg (fun M : Matrix (A × A) (A × A) K => M r s)
    (slot_back_inverse U V C _ inv back))

set_option maxHeartbeats 630000 in
theorem siteSlot_matrix (read : (heads.siteSlotRead joint x v a square) H L₁)
    (large : d < p x) (t : (W).Positions v) {m : ℕ} (e₁ : (row₀) t ≃ Fin m)
    (ordinal : ∀ y,(e₁ y).val = (heads.pointLetter joint x v a t.1 square t.2 y).val) :
    let pos := localHead (T:=T) (ρ:=ρ) (e:=e) (i₀:=i₀) (z:=z) (G:=G) x v t.1
    let cut := heads.localBlockEquiv x v t.1 (a t.1)
    let num := heads.numberedSlots pos (((B).rename ⟨v,t.1⟩).axis t.2)
    let Z := heads.slotAtNumber joint pos num cut
    let U := (H t).submatrix e₁.symm e₁.symm
    let V := (L₁ t).submatrix e₁.symm e₁.symm
    (if dual (pin) v t.1 then stack Vᵀ Uᵀ else stack U V) =
      Matrix.of (fun i j => Z (i.1.val,i.2.val) (j.1.val,j.2.val)) := by
  let pos := localHead (T:=T) (ρ:=ρ) (e:=e) (i₀:=i₀) (z:=z) (G:=G) x v t.1
  let cut := heads.localBlockEquiv x v t.1 (a t.1)
  let num := heads.numberedSlots pos (((B).rename ⟨v,t.1⟩).axis t.2)
  let current := heads.physicalPortSearchedRouteSlot joint x v a t.1 t.2 square
  let old := heads.physicalPortMaskRouteSlot x v a t.1 t.2 large
  exact @slot_array_of_back ((row₀) t) D (Ω x) _
    (((W).item ⟨v,t.1⟩).L.dim (a t.1) t.2) _ (fun y z => Classical.propDecidable (y = z))
    m (H t) (L₁ t) e₁ (dual (pin) v t.1) (heads.slotAtNumber joint pos num cut)
    (fun y => (heads.pointLetter joint x v a t.1 square t.2 y).val) ordinal
    old.U old.V current.V old.inverse (read t.1 t.2).2
    (heads.pointSlot_hit joint x v a t.1 square t.2 large)

end Holant.Oracle.Modular.TerminalProjectors
