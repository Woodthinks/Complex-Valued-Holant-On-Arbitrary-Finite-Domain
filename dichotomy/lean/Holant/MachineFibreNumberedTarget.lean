import Holant.MachineFibreNumberedSelection
import Holant.ResidueTerminalVisitTargetSlot

/-! Ordinal identification of the target letters in the compact transition. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Channel.Filtration.Physical Oracle.Chart Oracle.Chart.Transfer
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
local notation "src" => (fun q : heads.LiveVisit => code q.val)
local notation "node" => (fun q : heads.LiveVisit => ((S q.val.origin).formalIncidence q.val.start).1)
local notation "ports" => (fun q : heads.LiveVisit => (S q.val.origin).pos (node q))
local notation "length" => (fun q : heads.LiveVisit => (ports q).entries.length)
local instance : NeZero d := ⟨Fintype.card_ne_zero⟩

variable (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst)
  heads.P heads.guardedSlot)

namespace VisitBranch
variable {p : X → ℕ} [∀ x,CharP (J x) (p x)]
  (t : Oracle.Sizes × (ℕ × ℕ × ℕ × ℕ)) (first : Input heads joint t)
local notation "Y" => (Input heads joint t)
local notation "q" => (fun y : Y => y.val.val.val)
local notation "root" => (fun y : Y => (q y).origin)
local notation "source" => (fun y : Y => code (q y))
local notation "axis" => (targetAxis heads joint t first)
local notation "shape₀" => (slotShape (D := D) t (axis).1)
local notation "slot₀" => (axis).2
local notation "head" => (fun y : Y => (⟨root y,(S (root y)).formalWire (q y).finish⟩ : Data.HeadRequest S))


omit [∀ x,Fintype (J x)] in
theorem targetSlot_native_numbered (large : ∀ x,d < p x) (y : Y)
    (j : Fin d) (hit : visitTarget (q y) = j) (nz : heads.P (head y) j ≠ 0)
    (pos : 0 < (heads.nativeShape joint (root y) (q y).finish j nz
      ((S (root y)).formalSlot (q y).finish)).val) :
    ∃ a : heads.nativeLetters joint (root y) (q y).finish j nz ≃ Letter (D:=D) t axis,
      (∀ u,(a u).val = u.val) ∧
      SlotLift.Numbered (θ (root y)).toRingHom (Sites.Selection.matrixAlphabet D)
        (targetSlot heads joint t first large y)
        (heads.extendedSlot joint (root y) (q y).finish j nz pos (large (root y))) a :=
  heads.selectedRouteEnd_numbered joint root (fun y => (q y).finish) (fun y => visitTarget (q y))
    (target_sector_live heads joint t first) shape₀ (target_shape_fixed heads joint t first)
    slot₀ (target_slot_fixed heads joint t first) (target_slot_positive heads joint t first)
    (fun y => Oracle.Chart.JointFrame.shape_unit (J (root y)) (large (root y)) shape₀ slot₀)
    y j hit nz pos (large (root y))

end VisitBranch
end Holant.Oracle.Modular.TerminalProjectors
