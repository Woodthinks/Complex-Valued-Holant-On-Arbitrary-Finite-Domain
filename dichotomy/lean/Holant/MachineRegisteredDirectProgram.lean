import Holant.MachineRegisteredWeightedContraction

import Holant.MachineRegisteredPanelEvaluation
import Holant.MachineRegisteredSitePanel

/-! Uniform assembly of the registered terminal computation. Every
site test refers to the same physical row and the same permuted line
coordinates as the product used to evaluate the registered block. -/
set_option autoImplicit false
set_option quotPrecheck false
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
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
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
  {q : Index Q} {a : ℕ}

open Data.TerminalLineAlphabet Oracle.Routing Pauli.Sites.Selection Many.Restart
attribute [local instance] Pauli.Route.sumFintype

variable {w r m : ℕ} {n : X → ℕ} (bound : Fintype.card D ≤ w)
  (width : max 1 (Fintype.card D * (Fintype.card D)^2) ≤ w)
  (site : ∀ x,Oracle.Transfer.Site (Data.TerminalAlphabet.sort heads.P bound x)
    (n x) (Fintype.card D) r (J x))
  (guide : ∀ x,Oracle.Tour.Guide (n x) (Fintype.card D))
  (π : Equiv.Perm (Fin r × Fin r)) (limited : ∀ x,(site x).Limited (guide x) w)

local notation "PN" => (fun x => Oracle.Transfer.Site.panelRegrouped (site x)
  (Data.TerminalLineAlphabet.sort (l := d^2) heads.P heads.pointCount width x)
  (guide x) π (limited x))


variable (pop : ∀ x c,0 < (Data.TerminalAlphabet.labels heads.P ⟨x,c⟩).length)
  (line : ∀ x,heads.PointOrder x)
  (codes : ∀ x,heads.DirectCodes x)
  (f : ∀ x v,(ports (G x) v → D) → ℂ)

local notation "Batch" => {x : X // (PN x).batch.inhabited}
local notation "Family₀" => (fun x pre => (PN x).sharedFamily (heads.physicalCatalog x)
  (heads.permutedCatalog x (pop x) (line x) (codes x)) pre (model x).model.restart.valid)
local notation "labels₀" => (fun x => Layout.sorts (PN x).U.sort (PN x).V.sort (PN x).W.sort)
local notation "ν" => (fun x => (model x).model.place)

set_option maxHeartbeats 4900000 in
omit [(x : X) → Fintype (J x)] [∀ (x : X), CharP (J x) (p x)] in
theorem WeightedTerminalContraction.ofRegisteredPanel
    (extension : Extension.Indexed enc l q)
    (B : ∀ x,(PN x).choice → Option (Block (PN x).wire (Q x) d a))
    (presented : Presented enc PN m)
    (blocks : Blocks enc (fun x => (PN x).U) (fun x => (PN x).V) q B)
    (base : ∀ x : Batch,(PN x.val).row)
    (baseRead : Tape (fun x : Batch => enc x.val) (fun x => (PN x.val).S.row) base)
    (pre : ∀ x : Batch,Display.Catalog (model x.val).model.restart.pool (PN x.val).prefixLetters)
    (available : ∀ x v,Pauli.Assembly.Available ((model x).model.restart.sites.P v)
      (model x).model.restart.pool (f x v))
    (data : Data.InputData enc S) (ops : l.RingOps false (fun _ => True) enc)
    {m₀ : ℕ} (arity : ∀ x v,Fintype.card ((S x).I v) ≤ m₀)
    (countRead : ∀ {Y : Type} {code : Y → Word} (r : Y → X)
    (k : ∀ y,(terminalData T G ρ e i₀ z (r y)).C × Fin (Fintype.card D)),
    Computes code (fun y => enc (r y)) → Book.Read code
      (fun y => registerBook («S» := terminalData T G ρ e i₀ z) (a := Fintype.card D) (r y)) k →
    ∀ i,Counts code (fun y => heads.pointCount (r y) (k y).1 (k y).2 i))
    (given : ∀ {Y : Type} {code : Y → Word} (t : Y → X) (v : ∀ y,(S (t y)).W)
      (q : ∀ y,heads.PointBlocks (t y)) (u : ∀ y,heads.PointLines (t y)),
      Computes code (fun y => enc (t y)) →
      Book.Read code (fun y => (S (t y)).nodes) v →
      Tape code (fun y => (Data.TerminalAlphabet.sort heads.P bound (t y)).schema.row) q →
      Tape code (fun y => (Data.TerminalLineAlphabet.sort (l := d^2) heads.P
        heads.pointCount width (t y)).schema.row) u →
      (∀ y,heads.siteAligned (t y) bound (q y) (u y) (v y)) →
      Tests code (fun y => heads.pointSiteTest (t y) (pop _) bound (f _) (q y)
        (heads.permuteRow (t y) (pop _) (line _) (u y)) (v y)))
    (j : ∀ x,Q x →+* Ω x)
    (evaluated : ∀ x c u,heads.EvaluatesLine x (pop x) (line x) bound (f x) c u
      (j x (Block.lines (B x c) u)))
    (hloc : ∀ x : Batch,(PN x.val).Local)
    (trials : ∀ (x : Batch) t,
      ((Family₀ x.val (pre x)).integral (ν x.val).A.subtype).Realizes (ν x.val).reduce
        (labels₀ x.val) ((PN x.val).constraint (base x) t).rel)
    (scalar : ∀ x : Batch,(Family₀ x.val (pre x)).residue (ν x.val).A.subtype (ν x.val).reduce
      (labels₀ x.val) (fun y : (PN x.val).row => j x.val (Block.contraction (B x.val ((PN x.val).physical y)))))
    (small : ∀ x,w < p x)
    (clear : ∀ x c,(∑ u,Block.lines (B x c) u) ≠ 0 →
      (Block.clear (B x c) ↔ ∀ t,((PN x).batch.trial t).accepts c))
    (name : ∀ x,(PN x).choice ↪ ((S x).C → Fin d))
    (cover : ∀ x t,(∀ r,heads.P ⟨x,r⟩ (t r) ≠ 0) → t ∈ Set.range (name x))
    (exactBlock : ∀ x c,Block.contraction (B x c) =
      algebraMap (J x) (Q x) ((S x).terminalSectorValue (algebraMap (K x) (J x))
        (fun r => frames.U ⟨x,r⟩) (fun r => frames.V ⟨x,r⟩) (name x c))) :
    Nonempty (WeightedTerminalContraction heads p frames) := by
  let count (x : Batch) := (S x.val).nodes.entries.length
  let scope (x : Batch) := heads.siteInputs x.val bound width (site _) (guide _) π (limited _)
  let values (x : Batch) := heads.siteValue x.val (pop _) bound width (site _) (guide _)
    π (limited _) (line _) (Q x.val) (f _)
  let R := fun x : Batch => fun _ : (PN x.val).choice => RegisteredReset.direct (PN x.val).wire
  let C := fun x : Batch => Family₀ x.val (pre x)
  have size : Counts (fun x : Batch => enc x.val) count :=
    data.nodes.count.read Subtype.val (.identity _)
  refine WeightedTerminalContraction.ofRepeated heads p frames (P := PN)
    (width := m₀ * (d+1)) extension B presented blocks base scope values baseRead size ?_ ?_ ?_
    R ?_ C (fun x => j x.val) hloc ?_ ?_ ?_ ?_ trials ?_ scalar small clear name cover exactBlock
  · exact fun x i => heads.siteInputs_short x.val bound width (site _) (guide _) π
      (limited _) (arity _) i
  · intro Y code r i hr hi
    exact heads.siteInputs_read bound width site guide π limited data (Subtype.val ∘ r) i hr hi
  · intro Y code r i hr hi
    exact heads.siteValue_read bound width site guide π limited pop line (κ := Q) f data ops
      countRead given presented (Subtype.val ∘ r) i hr hi
  · intro Y code r v u i hr hv hi hu
    exact hu
  · intro x i y z hz
    exact heads.siteValue_depends x.val (pop _) bound width (site _) (guide _) π (limited _)
      (line _) (Q x.val) (f _) i y z hz
  · intro x i
    exact heads.siteValue_realized x.val (pop _) (line _) (codes _) bound width (site _)
      (guide _) π (limited _) (f _) (available _) (κ := Q x.val) (pre x) i
  · exact fun _ _ _ _ => rfl
  · intro x y
    exact heads.direct_line_support x.val (pop _) (line _) bound width (site _) (guide _) π
      (limited _) (f _) (B x.val) (j _) (evaluated _) y
  · intro x
    exact heads.direct_line_residue x.val (pop _) (line _) (codes _) bound width (site _)
      (guide _) π (limited _) (f _) (available _) (pre x) (B x.val) (j _) (evaluated _)

end Holant.Oracle.Modular
