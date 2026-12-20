import Holant.ResidueTerminalJointEvaluation
import Holant.MachineRouteWeightedSum

/-! Terminal contraction with a line table that may use redundant
physical names while detecting the same registered blocks. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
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

structure WeightedLiveRouted {w q a : ℕ} {k : Type} [Field k] (P : Panel w)
    (frame : P.choice → Option (Block P.wire k q a)) where
  base : P.row
  count : ℕ
  conditions : Fin count → Constraint P.S.D
  line : P.choice → P.wire → k

def WeightedLiveRouted.routed {w q a : ℕ} {k : Type} [Field k] {P : Panel w}
    {frame : P.choice → Option (Block P.wire k q a)} (C : WeightedLiveRouted P frame) :
    WeightedRouted w k q a := ⟨P,C.base,C.count,C.conditions,frame,C.line⟩

set_option genSizeOf false in
set_option genInjectivity false in
structure WeightedTerminalContraction where
  field : X → Type
  [fieldOps : ∀ x,Field (field x)]
  [fieldSize : ∀ x,Fintype (field x)]
  [fieldEq : ∀ x,DecidableEq (field x)]
  [fieldAlg : ∀ x,Algebra (J x) (field x)]
  [fieldChar : ∀ x,CharP (field x) (p x)]
  index : Index field
  extension : Extension.Indexed enc l index
  width : ℕ
  arity : ℕ
  localScope : ℕ
  panel : X → Panel width
  blocks : ∀ x,(panel x).choice → Option (Block (panel x).wire (field x) d arity)
  presented : Presented enc panel localScope
  route : ∀ x : {x // (panel x).batch.inhabited},WeightedLiveRouted (panel x.val) (blocks x.val)
  program : WeightedProgram (fun x : {x // (panel x).batch.inhabited} => enc x.val)
    (index.pull Subtype.val) (fun x => (route x).routed) localScope
  good : ∀ x,(route x).routed.Good
  small : ∀ x,width < p x
  clear : ∀ x a,(∑ j,Block.lines (blocks x a) j) ≠ 0 →
    (Block.clear (blocks x a) ↔ ∀ j,((panel x).batch.trial j).accepts a)
  name : ∀ x,(panel x).choice ↪ ((S x).C → Fin d)
  cover : ∀ x q,(∀ a,heads.P ⟨x,a⟩ (q a) ≠ 0) → q ∈ Set.range (name x)
  exactBlock : ∀ x j,Block.contraction (blocks x j) =
    algebraMap (J x) (field x) ((S x).terminalSectorValue (algebraMap (K x) (J x))
      (fun a => frames.U ⟨x,a⟩) (fun a => frames.V ⟨x,a⟩) (name x j))

attribute [instance] WeightedTerminalContraction.fieldOps WeightedTerminalContraction.fieldSize
  WeightedTerminalContraction.fieldEq WeightedTerminalContraction.fieldAlg WeightedTerminalContraction.fieldChar

omit [∀ (x : X), IsAlgClosed (Ω x)] [(x : X) → Fintype (J x)] [(x : X) → DecidableEq (J x)] [∀ (x : X), CharP (J x) (p x)] in
theorem WeightedTerminalContraction.value (C : WeightedTerminalContraction heads p frames)
    (large : ∀ x,d < p x) :
    l.Val enc (fun x => algebraMap (K x) (J x) ((S x).value)) := by
  apply C.extension.down
  let _ (x : X) : Algebra (S x).K (J x) := inferInstanceAs (Algebra (K x) (J x))
  have value := terminal_sum_eq (fun x => algebraMap (J x) (C.field x)) frames
    (fun x a => scan.active x (a,false)) heads.padded (fun x a => heads.total ⟨x,a⟩) scan.active_at_head
    C.panel C.blocks C.name C.cover C.exactBlock
  refine Index.Item.cases _ C.presented.routes.available ?_ ?_
  · exact (C.program.sum (C.extension.field.read Subtype.val (.identity _))
      (fun x => large x.val) (fun x => C.small x.val) C.good).cong (fun x => value x.val)
  · refine (C.extension.field.zero.read Subtype.val (.identity _)).cong fun x => ?_
    symm
    refine (value x.val).symm.trans ?_
    exact Finset.sum_eq_zero fun a _ =>
      (C.panel x.val).block_zero_of_empty (C.blocks x.val) x.property (C.clear x.val) a

omit [∀ (x : X), IsAlgClosed (Ω x)] [(x : X) → Fintype (J x)] [(x : X) → DecidableEq (J x)] [∀ (x : X), CharP (J x) (p x)] in
theorem WeightedTerminalContraction.ofBlocks
    {Q : X → Type} [∀ x,Field (Q x)] [∀ x,Fintype (Q x)] [∀ x,DecidableEq (Q x)]
    [∀ x,Algebra (J x) (Q x)] [∀ x,CharP (Q x) (p x)]
    {q : Index Q} (extension : Extension.Indexed enc l q)
    {w a m : ℕ} {P : X → Panel w}
    (B : ∀ x,(P x).choice → Option (Block (P x).wire (Q x) d a))
    (presented : Presented enc P m) (blocks : Blocks enc (fun x => (P x).U) (fun x => (P x).V) q B)
    (localData : ∀ x : {x // (P x).batch.inhabited},WeightedLiveRouted (P x.val) (B x.val))
    (base : Tape (fun x : {x // (P x).batch.inhabited} => enc x.val)
      (fun x => (P x.val).S.row) (fun x => (localData x).base))
    (conditions : Constraints (fun x : {x // (P x).batch.inhabited} => enc x.val)
      (fun x => (P x.val).S) (fun x => (localData x).conditions))
    (line : Lines (fun x : {x // (P x).batch.inhabited} => enc x.val)
      (fun x => (P x.val).U) (fun x => (P x.val).V) (q.pull Subtype.val)
      (fun x => (localData x).line))
    (good : ∀ x,(localData x).routed.Good) (large : ∀ x,w < p x)
    (clear : ∀ x a,(∑ j,Block.lines (B x a) j) ≠ 0 →
      (Block.clear (B x a) ↔ ∀ j,((P x).batch.trial j).accepts a))
    (name : ∀ x,(P x).choice ↪ ((S x).C → Fin d))
    (cover : ∀ x q,(∀ a,heads.P ⟨x,a⟩ (q a) ≠ 0) → q ∈ Set.range (name x))
    (exactBlock : ∀ x j,Block.contraction (B x j) =
      algebraMap (J x) (Q x) ((S x).terminalSectorValue (algebraMap (K x) (J x))
        (fun a => frames.U ⟨x,a⟩) (fun a => frames.V ⟨x,a⟩) (name x j))) :
    Nonempty (WeightedTerminalContraction heads p frames) := by
  refine ⟨{
    field := Q
    index := q
    extension := extension
    width := w
    arity := a
    localScope := m
    panel := P
    blocks := B
    presented := presented
    route := localData
    program := ⟨presented.read Subtype.val (.identity _),base,conditions,line,?_⟩
    good := good
    small := large
    clear := clear
    name := name
    cover := cover
    exactBlock := exactBlock }⟩
  exact ⟨fun r v hr hv => blocks.active (Subtype.val ∘ r) v hr hv,
    fun r v t hr hv ht => blocks.data (Subtype.val ∘ r) v t hr hv ht⟩

def WeightedTerminalContraction.reframe (C : WeightedTerminalContraction heads p frames)
    (F' : SectorFrames ((Data.wireIndex S).inspect enc) (l.pull Sigma.fst) heads.P) :
    WeightedTerminalContraction heads p F' where
  field := C.field
  index := C.index
  extension := C.extension
  width := C.width
  arity := C.arity
  localScope := C.localScope
  panel := C.panel
  blocks := C.blocks
  presented := C.presented
  route := C.route
  program := C.program
  good := C.good
  small := C.small
  clear := C.clear
  name := C.name
  cover := C.cover
  exactBlock x j := (C.exactBlock x j).trans
    (congrArg (algebraMap (J x) (C.field x))
      (Data.terminalSectorValue_change frames F' x (algebraMap (K x) (J x)) (C.name x j)))

omit [∀ (x : X), IsAlgClosed (Ω x)] [(x : X) → Fintype (J x)] [(x : X) → DecidableEq (J x)] [∀ (x : X), CharP (J x) (p x)] in
theorem WeightedTerminalContraction.frame_iff
    (F' : SectorFrames ((Data.wireIndex S).inspect enc) (l.pull Sigma.fst) heads.P) :
    Nonempty (WeightedTerminalContraction heads p frames) ↔
      Nonempty (WeightedTerminalContraction heads p F') :=
  ⟨fun ⟨C⟩ => ⟨WeightedTerminalContraction.reframe heads p frames C F'⟩,
   fun ⟨C⟩ => ⟨WeightedTerminalContraction.reframe heads p F' C frames⟩⟩

def TerminalContraction.weighted (C : TerminalContraction heads p frames) :
    WeightedTerminalContraction heads p frames where
  field := C.field
  index := C.index
  extension := C.extension
  width := C.width
  arity := C.arity
  localScope := C.localScope
  panel := C.panel
  blocks := C.blocks
  presented := C.presented
  route x := ⟨(C.route x).base,(C.route x).count,(C.route x).conditions,
    Block.lines ∘ C.blocks x.val⟩
  program := C.program.weighted (C.extension.field.read Subtype.val (.identity _))
  good x := ((C.route x).routed.weighted_good_iff).mpr (C.good x)
  small := C.small
  clear := C.clear
  name := C.name
  cover := C.cover
  exactBlock := C.exactBlock

end Holant.Oracle.Modular

namespace Holant.Oracle.Modular
open Oracle.Chart JointFrame Weyl

variable {X D : Type} [Fintype D]
  {K J Ω : X → Type} [∀ x,Field (K x)] [∀ x,Field (J x)] [∀ x,Fintype (J x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (J x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,IsAlgClosed (Ω x)]

/-- One graph-independent degree supports both joint-frame search and
the subsequent splitting of a packet of at most d² lines. -/
theorem terminal_degree_with_packets (θ : ∀ x,J x →ₐ[K x] Ω x) (d : ℕ) :
    ∃ n,0 < n ∧ TerminalDegree (D := D) (I := Fin d) θ d n ∧
      (d ^ 2).factorial ∣ n := by
  let _ (x : X) : Algebra (J x) (Ω x) := (θ x).toRingHom.toAlgebra
  obtain ⟨u,positive,shapes,registers⟩ := terminal_degree (D := D) J Ω (I := Fin d) d
  let count := (d ^ 2).factorial
  refine ⟨u * count,Nat.mul_pos positive (Nat.factorial_pos _),?_,dvd_mul_left count u⟩
  constructor
  · intro s x a solv L _ _ _ degree
    exact shapes s x a solv L (dvd_trans (dvd_mul_right u count) degree)
  · intro j s x a solv L _ _ _ degree
    exact registers j s x a solv L (dvd_trans (dvd_mul_right u count) degree)

end Holant.Oracle.Modular

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Chart.JointFrame Many.Restart Pauli
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)] [∀ x,IsAlgClosed (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,DecidableEq (J x)] [∀ x,Algebra (K x) (J x)]
  {p : X → ℕ} [∀ x,Fact (p x).Prime] [∀ x,CharP (J x) (p x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M N : FiniteForm.Menu} {E : Set ℂ}

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M)
    (L := UniformNormalMenus.bookPalette D b M N) (E := UniformNormalMenus.bookExclusions D b M N E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)

omit [(x : X) → DecidableEq (J x)] in
theorem evaluate_with_weighted_joint (ops : l.RingOps false (fun _ => True) enc)
    (large : ∀ x,d < p x)
    (compile : ∀ (Q : X → Type) [∀ x,Field (Q x)] [∀ x,Fintype (Q x)] [∀ x,DecidableEq (Q x)]
      [∀ x,Algebra (J x) (Q x)] [∀ x,Algebra (K x) (Q x)] [∀ x,IsScalarTower (K x) (J x) (Q x)]
      [∀ x,CharP (Q x) (p x)] (q : Index Q) (ext : Extension.Indexed enc l q)
      (η : ∀ x,Q x →ₐ[K x] Ω x)
      (agrees : ∀ x a,η x (algebraMap (J x) (Q x) a) = θ x a)
      (_packetDegree : ∀ x,(d ^ 2).factorial ∣ Module.finrank (J x) (Q x))
      (joint : Aligned d ((Data.wireIndex S).inspect enc) (q.pull Sigma.fst)
        (heads.extend ext η agrees (fun x a => (IsScalarTower.algebraMap_apply (K x) (J x) (Q x) a).symm)).P
        (heads.extend ext η agrees (fun x a => (IsScalarTower.algebraMap_apply (K x) (J x) (Q x) a).symm)).guardedSlot),
      Nonempty (WeightedTerminalContraction
        (heads.extend ext η agrees (fun x a => (IsScalarTower.algebraMap_apply (K x) (J x) (Q x) a).symm))
        p joint.sectors)) :
    l.Val enc (fun x => algebraMap (K x) (J x) ((S x).value)) := by
  obtain ⟨n,positive,shapes,packets⟩ := terminal_degree_with_packets (D := D) θ d
  apply Extension.enlarge p ops n positive
  intro Q field finite decidable algebra characteristic q ext degree
  let _ (x : X) : Algebra (K x) (Q x) :=
    ((algebraMap (J x) (Q x)).comp (algebraMap (K x) (J x))).toAlgebra
  let _ (x : X) : IsScalarTower (K x) (J x) (Q x) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨η,agrees⟩ := lift_terminal_extension (Q := Q) θ
  let compatible := fun x a => (IsScalarTower.algebraMap_apply (K x) (J x) (Q x) a).symm
  obtain ⟨joint⟩ := heads.recover_joint_alignment_complete ext η agrees compatible n shapes
    (fun x => (degree x) ▸ dvd_refl n)
  have packetDegree : ∀ x,(d ^ 2).factorial ∣ Module.finrank (J x) (Q x) :=
    fun x => (degree x).symm ▸ packets
  obtain ⟨C⟩ := compile Q q ext η agrees packetDegree joint
  exact (WeightedTerminalContraction.value _ _ _ C large).cong fun x =>
    IsScalarTower.algebraMap_apply (K x) (J x) (Q x) ((S x).value)

end Holant.Oracle.Modular.TerminalProjectors
