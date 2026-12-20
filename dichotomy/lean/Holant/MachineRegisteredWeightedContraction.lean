import Holant.MachineRegisteredWeightedRoute
import Holant.ResidueTerminalWeightedProgram

/-! Build the terminal contraction for a registered table with redundant
physical line names. Only inhabited batches need a base row, a reset
reader, or physical probes. Empty batches use the original block test. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace Holant.Oracle.Modular
open Channel.Filtration Integral UniformNormalMenus Pauli Oracle.Chart
open Oracle.Routing ClassicalSum
open scoped Classical
attribute [local instance] tupleSort Holant.ClassicalSum.Family.tupleEq

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Integral.Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)] [∀ x,IsAlgClosed (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,DecidableEq (J x)] [∀ x,Algebra (K x) (J x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M N : FiniteForm.Menu} {E : Set ℂ}

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M)
  (L := bookPalette D b M N) (E := bookExclusions D b M N E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x} (heads : TerminalProjectors (l := l) model scan θ)
  (p : X → ℕ) [∀ x,CharP (J x) (p x)]
  (frames : SectorFrames ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst) heads.P)

variable [∀ x,CharP (Ω x) (p x)]
  {Q : X → Type} [∀ x,Field (Q x)] [∀ x,Fintype (Q x)] [∀ x,DecidableEq (Q x)]
  [∀ x,Algebra (J x) (Q x)] [∀ x,CharP (Q x) (p x)]
  {q : Index Q} {w a m width : ℕ} {P : X → Panel w}

omit [∀ x,IsAlgClosed (Ω x)] [∀ x,Fintype (J x)] [∀ x,DecidableEq (J x)]
  [∀ x,CharP (J x) (p x)] in
theorem WeightedTerminalContraction.ofRepeated
    (extension : Extension.Indexed enc l q)
    (B : ∀ x,(P x).choice → Option (Block (P x).wire (Q x) d a))
    (presented : Presented enc P m)
    (blocks : Blocks enc (fun x => (P x).U) (fun x => (P x).V) q B)
    (base : ∀ x : {x : X // (P x).batch.inhabited},(P x.val).row)
    {n : {x : X // (P x).batch.inhabited} → ℕ} (scope : ∀ x : {x : X // (P x).batch.inhabited},Fin (n x) → List (P x.val).S.I)
    (value : ∀ x : {x : X // (P x).batch.inhabited},Fin (n x) → (P x.val).row → Q x.val)
    (baseRead : Tape (fun x : {x : X // (P x).batch.inhabited} => enc x.val) (fun x => (P x.val).S.row) base)
    (count : Counts (fun x : {x : X // (P x).batch.inhabited} => enc x.val) n) (short : ∀ x i,(scope x i).length ≤ width)
    (scopeRead : ∀ {Y : Type} {code : Y → Word} (r : Y → {x : X // (P x).batch.inhabited}) (i : ∀ y,Fin (n (r y))),
      Computes code (fun y => enc (r y).val) → Counts code (fun y => (i y).val) →
      Tape code (fun y => Tape.array (P (r y).val).S.name) (fun y => scope (r y) (i y)))
    (testRead : ∀ {Y : Type} {code : Y → Word} (r : Y → {x : X // (P x).batch.inhabited}) (i : ∀ y,Fin (n (r y))),
      Computes code (fun y => enc (r y).val) → Counts code (fun y => (i y).val) →
      Checkable code (fun y => (P (r y).val).S) (fun y z => decide (value (r y) (i y) z ≠ 0)))
    (R : ∀ x : {x : X // (P x).batch.inhabited},(P x.val).choice → RegisteredReset (P x.val).wire)
    (cell : ∀ {Y : Type} {code : Y → Word} (r : Y → {x : X // (P x).batch.inhabited})
      (v : ∀ y,(P (r y).val).choice) (u : ∀ y,(P (r y).val).wire) (i : ∀ y,(P (r y).val).V.I),
      Computes code (fun y => enc (r y).val) →
      Tape code (fun y => (P (r y).val).U.schema.row) v →
      Tape code (fun y => (P (r y).val).V.name) i →
      Tape code (fun y => (P (r y).val).V.letter (i y)) (fun y => u y (i y)) →
      Tape code (fun y => (P (r y).val).V.letter (i y))
        (fun y => (R (r y) (v y)).reset (u y) (i y)))
    (C : ∀ x : {x : X // (P x).batch.inhabited},ClassicalSum.Family (P x.val).D)
    (j : ∀ x : {x : X // (P x).batch.inhabited},Q x.val →+* Ω x.val)
    (hloc : ∀ x : {x : X // (P x).batch.inhabited},(P x.val).Local)
    (depends : ∀ x : {x : X // (P x).batch.inhabited},∀ i (u t : (P x.val).row),(∀ r ∈ scope x i,u r = t r) → value x i u = value x i t)
    (tested : ∀ x i,((C x).integral (model x.val).model.place.A.subtype).Realizes (model x.val).model.place.reduce
      (Layout.sorts (P x.val).U.sort (P x.val).V.sort (P x.val).W.sort) {y | value x i y ≠ 0})
    (fixed : ∀ x : {x : X // (P x).batch.inhabited},∀ c u,Block.lines (B x.val c) u ≠ 0 → (R x c).reset u = u)
    (support : ∀ x : {x : X // (P x).batch.inhabited},∀ y : (P x.val).row,
      (P x.val).repeatedLines (B x.val) (R x) (Layout.physical y) (Layout.lines y) ≠ 0 ↔
        ∀ i,value x i y ≠ 0)
    (trials : ∀ x t,((C x).integral (model x.val).model.place.A.subtype).Realizes (model x.val).model.place.reduce
      (Layout.sorts (P x.val).U.sort (P x.val).V.sort (P x.val).W.sort) ((P x.val).constraint (base x) t).rel)
    (lines : ∀ x,(C x).residue (model x.val).model.place.A.subtype (model x.val).model.place.reduce (Layout.sorts (P x.val).U.sort (P x.val).V.sort (P x.val).W.sort)
      (fun y : (P x.val).row => j x ((P x.val).repeatedLines (B x.val) (R x)
        (Layout.physical y) (Layout.lines y))))
    (scalar : ∀ x,(C x).residue (model x.val).model.place.A.subtype (model x.val).model.place.reduce (Layout.sorts (P x.val).U.sort (P x.val).V.sort (P x.val).W.sort)
      (fun y : (P x.val).row => j x (Block.contraction (B x.val (Layout.physical y)))))
    (small : ∀ x,w < p x)
    (clear : ∀ x c,(∑ u,Block.lines (B x c) u) ≠ 0 →
      (Block.clear (B x c) ↔ ∀ t,((P x).batch.trial t).accepts c))
    (name : ∀ x,(P x).choice ↪ ((S x).C → Fin d))
    (cover : ∀ x t,(∀ r,heads.P ⟨x,r⟩ (t r) ≠ 0) → t ∈ Set.range (name x))
    (exactBlock : ∀ x c,Block.contraction (B x c) =
      algebraMap (J x) (Q x) ((S x).terminalSectorValue (algebraMap (K x) (J x))
        (fun r => frames.U ⟨x,r⟩) (fun r => frames.V ⟨x,r⟩) (name x c))) :
    Nonempty (WeightedTerminalContraction heads p frames) := by
  let route (x : {x : X // (P x).batch.inhabited}) := WeightedLiveRouted.ofRegistered (P x.val) (B x.val)
    (base x) (scope x) (value x) ((P x.val).repeatedLines (B x.val) (R x))
  have view : Presented (fun x : {x : X // (P x).batch.inhabited} => enc x.val) (fun x : {x : X // (P x).batch.inhabited} => P x.val) m := presented.read Subtype.val (.identity _)
  refine WeightedTerminalContraction.ofBlocks heads p frames extension B presented blocks
    route baseRead ?_ ?_ ?_ small clear name cover exactBlock
  · exact view.registeredConditions_read (value := value) baseRead count short scopeRead testRead
  · have subset : Blocks (fun x : {x : X // (P x).batch.inhabited} => enc x.val) (fun x => (P x.val).U) (fun x => (P x.val).V)
        (q.pull Subtype.val) (fun x => B x.val) :=
      ⟨fun r v hr hv => blocks.active (Subtype.val ∘ r) v hr hv,
       fun r v t hr hv ht => blocks.data (Subtype.val ∘ r) v t hr hv ht⟩
    intro Y code r v l₀ hr hv hl
    exact Blocks.repeatedLines_of_cells (P := (fun x : {x : X // (P x).batch.inhabited} => P x.val))
      (extension.field.read Subtype.val (.identity _)) subset view.wires R cell r v l₀ hr hv hl
  · intro x
    have eq := EvaluationModel.prime_eq (model := model) (p x.val) x.val
    have hp : (p x.val).Prime := eq ▸ (model x.val).model.prime
    have hv : (model x.val).model.place.Rational (p x.val) := eq ▸ (model x.val).model.rational
    exact (P x.val).repeatedRoute_good (B x.val) (R x) (base x) (scope x) (value x)
      (model x.val).model.place (j x) hp hv (small x.val) (C x) (hloc x) (depends x) (tested x)
      (fixed x) (support x) (clear x.val) (trials x) (lines x) (scalar x)

end Holant.Oracle.Modular
