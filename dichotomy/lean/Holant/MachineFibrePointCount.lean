import Holant.MachineFibrePointMarked
import Holant.ResidueTerminalShapeAgreement
import Holant.MachineFibreJointDegree

/-! A reached line packet has as many letters as the square of the
searched slot dimension. At any other position it contributes one
identity letter. The lookup uses no assumptions on the input sector. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Tour Oracle.Book Many.Restart Pauli Pauli.Sites.Selection
open scoped Classical
attribute [local instance] ClassicalSum.tupleSort ClassicalSum.Family.tupleEq

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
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

variable {p : X → ℕ} [∀ x,CharP (Ω x) (p x)] [∀ x,CharP (J x) (p x)]
  (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc)
    (l.pull Sigma.fst) heads.P heads.guardedSlot)
  (large : ∀ x,(Fintype.card D) ^ 2 < p x)

include large in
omit [∀ x,Fintype (J x)] in
theorem pointCount_marked_shape (x : X) (c : (S x).C) (s j : Fin d)
    (h : heads.PointMarked ⟨x,c⟩ s j) :
    heads.pointCount x c s j = (joint.selectedShape ⟨x,c⟩ j h.choose s).val ^ 2 := by
  let u : Cut.Used (heads.P ⟨x,c⟩) := ⟨j,h.choose⟩
  rw [heads.pointCount_marked x c s j h,(heads.pointBasis x c s j h).size]
  have geom := heads.selectedShape_eq_geometric joint ⟨x,c⟩ u (large x)
  have degree := heads.geometricShape_at ⟨x,c⟩ u h.choose_spec.choose
  rw [h.choose_spec.choose_spec.1,← geom] at degree
  exact congrArg (fun n : ℕ => n ^ 2) degree.symm

local notation "Q" => Data.TerminalAlphabet.VisitRequest S d d
local notation "src" => Data.TerminalAlphabet.visitRequestCode («S» := S) (a := d) (b := d) enc



omit [(x : X) → Fintype (J x)] in
theorem pointMarked_read (live bond : Q → Prop) (data : Data.InputData enc S)
    (ops : l.RingOps false (fun _ => True) enc) {m : ℕ}
    (arity : ∀ x v,Fintype.card ((S x).I v) ≤ m)
    (liveRead : Tests src live) (bondRead : Tests src bond)
    (start : ∀ x u,heads.pointFreeSeed live bond x (heads.encodePoint x u) ↔
      (model x).model.scan.Selection.starts ((model x).model.scan.r.updated (model x).model.scan.adjusted (model x).model.phase) u)
    (edge : ∀ x u v,heads.pointStep live bond x (heads.encodePoint x u) (heads.encodePoint x v) ↔
      (model x).model.scan.Selection.link ((model x).model.scan.r.updated (model x).model.scan.adjusted (model x).model.phase) u v)
    {Y : Type} {code : Y → Word} (r : Y → X)
    (c : ∀ y,(S (r y)).C) (t : Y → Fin d)
    (hr : Computes code (fun y => enc (r y)))
    (first : Counts code (fun y => ((S (r y)).wires.order (c y)).val))
    (last : Counts code (fun y => (t y).val)) (j : Fin d) :
    Tests code (fun y => heads.PointMarked ⟨r y,c y⟩ (t y) j) := by
  let slot (y : Y) : Data.FormalEnd (S (r y)) d :=
    (finProdFinEquiv ((S (r y)).wires.order (c y),(t y)),false)
  have idx : Counts code (fun y => (slot y).1.val) := by
    apply ((first.mul (.const _ d)).add last).cong
    intro y
    change _ = (t y).val + d * ((S (r y)).wires.order (c y)).val
    rw [Nat.add_comm,Nat.mul_comm]
  have number : Tape code (fun _ => endCode) slot := by
    unfold slot
    exact Tape.of_pair (show Tape code (fun _ => Tape.number) (fun y => (slot y).1) from idx)
      (Tape.of_bool (Known.const _ false))
  have fixed : Read enc (fun x => functions (S x).wires (fun _ => Book.fixed (Fin d)))
      (fun _ _ => j) := by
    apply Book.tabulate data.wires
    intro Z input t c ht hc
    exact Book.fixed_read (Known.const _ j)
  exact (heads.choice_hit_read live bond data ops arity liveRead bondRead (fun _ _ => j) fixed
    (fun x => (model x).model.scan.r.updated (model x).model.scan.adjusted (model x).model.phase) start edge r slot hr number).iff (fun y => (heads.pointMarked_iff_hit (r y) (c y) (t y) j).symm)

omit [(x : X) → Fintype (J x)] in
include joint large in
theorem pointCount_read (live bond : Q → Prop) (data : Data.InputData enc S)
    (ops : l.RingOps false (fun _ => True) enc) {m : ℕ}
    (arity : ∀ x v,Fintype.card ((S x).I v) ≤ m)
    (liveRead : Tests src live) (bondRead : Tests src bond)
    (start : ∀ x u,heads.pointFreeSeed live bond x (heads.encodePoint x u) ↔
      (model x).model.scan.Selection.starts ((model x).model.scan.r.updated (model x).model.scan.adjusted (model x).model.phase) u)
    (edge : ∀ x u v,heads.pointStep live bond x (heads.encodePoint x u) (heads.encodePoint x v) ↔
      (model x).model.scan.Selection.link ((model x).model.scan.r.updated (model x).model.scan.adjusted (model x).model.phase) u v)
    {Y : Type} {code : Y → Word} (r : Y → X) (k : ∀ y,(S (r y)).C × Fin d)
    (hr : Computes code (fun y => enc (r y)))
    (hk : Read code (fun y => Data.TerminalLineAlphabet.registerBook («S» := S) (a := d) (r y)) k)
    (j : Fin d) :
    Counts code (fun y => heads.pointCount (r y) (k y).1 (k y).2 j) := by
  have first := Book.listed (data.wires.read r hr) (Book.left hk)
  have last := (Book.right hk).finite
  let q (y : Y) : Data.HeadRequest S := ⟨r y,(k y).1⟩
  let marked := fun y => heads.PointMarked (q y) (k y).2 j
  have test : Tests code marked := heads.pointMarked_read live bond data ops arity liveRead bondRead
    start edge r (fun y => (k y).1) (fun y => (k y).2) hr first last j
  have read : Computes code (fun y => (Data.wireIndex S).inspect enc (q y)) :=
    (Data.wireIndex S).call hr first
  have pos : Tests code (fun y => (k y).2) :=
    Known.finite fun i => (last.eq (.const _ i.val)).iff (fun _ => Fin.ext_iff.symm)
  apply Builds.cases marked test
  · let Z := {y // marked y}
    have shapes := joint.read_selectedShape (fun z : Z => q z.val) (fun _ => j)
      (fun z => z.property.choose) (read.pullback Subtype.val) (Unary.const _ j.val)
    have counts := (shapes.map₂ (pos.read (fun z : Z => z.val) (.identity _)) (fun shape i => (shape i).val ^ 2)).number id
    exact counts.cong (fun z =>
      (heads.pointCount_marked_shape joint large (r z.val) (k z.val).1 (k z.val).2 j z.property).symm)
  · exact (Unary.const _ 1).cong (fun z =>
      (heads.pointCount_unmarked (r z.val) (k z.val).1 (k z.val).2 j z.property).symm)

end Holant.Oracle.Modular.TerminalProjectors
