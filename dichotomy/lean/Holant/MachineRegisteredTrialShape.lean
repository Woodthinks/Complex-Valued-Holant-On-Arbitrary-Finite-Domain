import Holant.MachineRegisteredTrialNativeLine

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

namespace VisitBranch
open Oracle.Transfer UniformNormalMenus Pauli.Sites.Selection.Plan.Viewed

variable (t : Oracle.Sizes × (ℕ × ℕ × ℕ × ℕ)) (q : Input heads joint t)
local notation "request" => q.val.val.val
local notation "root" => (request).origin
local notation "v" => (((S root).formalIncidence (request).start).1)
local notation "W" => (model root).model.scan.Selection
local instance trialShapeLetterNE : ∀ i : Axis (D := D) t,Nonempty (Letter (D := D) t i) :=
  fun _ => ⟨⟨0,lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩⟩

variable (book : ∀ x,NormalBook (model x).model)
  (a : ((model ((q.val.val.val).origin)).model.scan.Selection).LabelsAt ((((terminalData T G ρ e i₀ z) ((q.val.val.val).origin)).formalIncidence (q.val.val.val).start).1)) (labels : (heads.visitPhysicalRows (q.val.val.val) a).val = (q.val.val.val).labels)
  (large : (Fintype.card D) ^ 2 < p ((q.val.val.val).origin)) (live : heads.visitCompressedLive joint (q.val.val.val))
  (i j : ((model ((q.val.val.val).origin)).model.scan.Selection).Positions ((((terminalData T G ρ e i₀ z) ((q.val.val.val).origin)).formalIncidence (q.val.val.val).start).1)) (different : i ≠ j)
  (source : physicalAxis heads joint t q i.1 i.2 = sourceAxis heads joint t q)
  (target : physicalAxis heads joint t q j.1 j.2 = targetAxis heads joint t q)
  (first : ((model ((q.val.val.val).origin)).model.scan.Selection).Row ((((terminalData T G ρ e i₀ z) ((q.val.val.val).origin)).formalIncidence (q.val.val.val).start).1) a i ≃ Letter (D := D) t (sourceAxis heads joint t q))
  (second : ((model ((q.val.val.val).origin)).model.scan.Selection).Row ((((terminalData T G ρ e i₀ z) ((q.val.val.val).origin)).formalIncidence (q.val.val.val).start).1) a j ≃ Letter (D := D) t (targetAxis heads joint t q))
  (firstRead : ∀ z,physicalRowEquiv heads joint t q a labels large z (sourceAxis heads joint t q) = first (z i))
  (secondRead : ∀ z,physicalRowEquiv heads joint t q a labels large z (targetAxis heads joint t q) = second (z j))
  (restRead : ∀ x y : Pauli.Change.Config ((model q.val.val.val.origin).model.scan.Selection.Row ((((terminalData T G ρ e i₀ z) q.val.val.val.origin).formalIncidence q.val.val.val.start).1) a),(∀ k,k ≠ i → k ≠ j → x k = y k) →
    ∀ k,k ≠ sourceAxis heads joint t q → k ≠ targetAxis heads joint t q →
      physicalRowEquiv heads joint t q a labels large x k = physicalRowEquiv heads joint t q a labels large y k)
  (align : Letter (D := D) t (sourceAxis heads joint t q) ≃ Letter (D := D) t (targetAxis heads joint t q))

include live different firstRead secondRead restRead in
omit [(x : X) → Fintype (J x)] in
/-- `firstRead`, `secondRead`, and `restRead` state the actual coordinate
identity supplied by the physical port and slot numbering. -/
theorem shapeBond_iff_physical :
    ∀ R₀ : Pauli.Sites.Selection.Plan.Viewed.Block (A := (model root).model.scan.diagonal) (F := (model root).model.placement.slots)
      (f := ((model root).model.scan.r.updated (model root).model.scan.adjusted (book root).original)) v a,
      shapeBond heads joint t (sourceAxis heads joint t q) (targetAxis heads joint t q)
        (axes_ne heads joint t q) align q ↔ R₀.ready.Bond i j := by
  intro R₀
  have line := shapeBond_iff_line heads joint t q a labels large i j different
    first second firstRead secondRead restRead align
  have native := native_visit_line heads joint t q book a labels large live i j different
    (first.trans (align.trans second.symm)) R₀
  exact line.trans native

end VisitBranch
end Holant.Oracle.Modular.TerminalProjectors
