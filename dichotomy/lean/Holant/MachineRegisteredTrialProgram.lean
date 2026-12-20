import Holant.MachineRegisteredDirectProgram
import Holant.MachineRegisteredTrials
import Holant.MachinePreparedRegistered

/-! Supply the base row, locality, scalar specialization and coverage
from the already chosen physical sector coordinates. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3500000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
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


local notation "name₀" => (Data.TerminalAlphabet.selected heads.P (h := bound))
local notation "reg₀" => (fun x => Data.TerminalLineAlphabet.sort
  (l := d^2) heads.P heads.pointCount width x)
local instance : NeZero d := ⟨Fintype.card_ne_zero⟩

set_option maxHeartbeats 4900000 in
omit [(x : X) → Fintype (J x)] [∀ (x : X), CharP (J x) (p x)] in
theorem registered_program
    (extension : Extension.Indexed enc l q)
    (B : ∀ x,(PN x).choice → Option (Block (PN x).wire (Q x) d a))
    (presented : Presented enc PN m)
    (blocks : Blocks enc (fun x => (PN x).U) (fun x => (PN x).V) q B)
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
    (orbit : ∀ x,(model x).BookOrbit)
    (siteReads : ∀ x,Oracle.Transfer.Site.Reads (site x))
    (tests : ∀ x,heads.TrialCatalog x (pop x) (line x) (codes x) bound width
      (site x) (guide x) π (limited x))
    (ψ : ∀ x,letI : Algebra (J x) (Ω x) := (θ x).toRingHom.toAlgebra; Q x →ₐ[J x] Ω x)
    (evaluated : ∀ x c u,letI : Algebra (J x) (Ω x) := (θ x).toRingHom.toAlgebra
      heads.EvaluatesLine x (pop x) (line x) bound (f x) c u
      ((ψ x).toRingHom (Block.lines (B x c) u)))
    (small : ∀ x,w < p x)
    (clear : ∀ x c,(∑ u,Block.lines (B x c) u) ≠ 0 →
      (Block.clear (B x c) ↔ ∀ t,((PN x).batch.trial t).accepts c))
    (exactBlock : ∀ x c,Block.contraction (B x c) =
      algebraMap (J x) (Q x) ((S x).terminalSectorValue (algebraMap (K x) (J x))
        (fun r => frames.U ⟨x,r⟩) (fun r => frames.V ⟨x,r⟩) (name₀ x c))) :
    Nonempty (WeightedTerminalContraction heads p frames) := by
  let _ : ∀ x, Algebra (J x) (Ω x) := fun x => (θ x).toRingHom.toAlgebra
  let r := (Subtype.val : Batch → X)
  let live : ∀ a,0 < (Data.TerminalAlphabet.labels heads.P a).length :=
    fun a => pop a.1 a.2
  let phys : ∀ x : Batch,(PN x.val).choice :=
    fun x => Data.TerminalAlphabet.base heads.P (h := bound) live x.val
  let lines : ∀ x : Batch,(PN x.val).wire :=
    fun x => Data.TerminalLineAlphabet.base (l := d^2) heads.P heads.pointCount (h := width) x.val
  have ha : Tape (fun x : Batch => enc x.val) (fun x => (PN x.val).U.schema.row) phys :=
    (Data.TerminalAlphabet.read_base heads.P data ops heads.pRead bound live).read r (.identity _)
  have hb : Tape (fun x : Batch => enc x.val) (fun x => (PN x.val).V.schema.row) lines :=
    (Data.TerminalLineAlphabet.read_base (l := d^2) heads.P heads.pointCount data ops
      heads.pRead countRead width).read r (.identity _)
  let active := fun x : Batch => x.property
  let base := Presented.baseRow (P := fun x : Batch => PN x.val) (a := phys) (b := lines) active
  have hr := (presented.read r (.identity _)).baseRow_read ha hb active
  choose pre trials using fun x : Batch => tests x.val x.property
  refine WeightedTerminalContraction.ofRegisteredPanel heads p frames bound width site guide π limited
    pop line codes f extension B presented blocks base hr pre available data ops arity countRead given
    (fun x => (ψ x).toRingHom) evaluated ?_ (fun x => trials x (base x)) ?_ small clear name₀ ?_ exactBlock
  · intro x
    exact Pauli.Route.regrouped_panel_local (site x.val) (reg₀ x.val)
      (guide x.val) π (limited x.val) (siteReads x.val)
  · intro x
    let u := x.val
    let ν₀ := (model u).model.place
    refine (PN u).physical_residue (heads.physicalCatalog u)
      (heads.permutedCatalog u (pop u) (line u) (codes u)) (pre x) (model u).model.restart.valid
      ν₀.A.subtype ν₀.reduce (f := fun c => (ψ u).toRingHom (Block.contraction (B u c))) ?_
    have same (c : (PN u).choice) : (ψ u).toRingHom (Block.contraction (B u c)) =
        θ u ((S u).terminalSectorValue (algebraMap (K u) (J u))
          (fun t => frames.U ⟨u,t⟩) (fun t => frames.V ⟨u,t⟩) (name₀ u c)) :=
      (congrArg (ψ u).toRingHom (exactBlock u c)).trans ((ψ u).commutes _)
    rw [funext same]
    exact heads.scalar_residue orbit frames u
  · exact fun x t ht => Data.TerminalAlphabet.selected_covers heads.P (h := bound) x t ht

end Holant.Oracle.Modular.TerminalProjectors
