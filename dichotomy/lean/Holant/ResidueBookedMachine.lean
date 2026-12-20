import Holant.PackedTerminalJointContraction
import Holant.ResidueBookedEvaluation
import Holant.ResidueTerminalAlphabet
import Holant.ResidueTerminalSectorValue
import Holant.ResidueTerminalSum
import Holant.MachineObserve

/-! Choose the booked models for a family of actual closed inputs, run
the ordered scan and read the terminal projectors in a common field. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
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

omit [∀ (x : X), IsAlgClosed (Ω x)] in
theorem EvaluationModel.prime_eq (p : ℕ) (x : X) [CharP (Ω x) p] :
    (model x).model.p = p := by
  have ambient := ringChar.eq (Ω x) p
  let _ : CharP (Ω x) (model x).model.p := (model x).model.characteristic
  exact (ringChar.eq (Ω x) (model x).model.p).symm.trans ambient

section
include model

omit [∀ (x : X), IsAlgClosed (Ω x)] in
theorem EvaluationModel.route_large (p : ℕ) (x : X) [CharP (Ω x) p] :
    d ^ 10 < p :=
  (EvaluationModel.prime_eq (model := model) p x) ▸ (model x).model.conditions.routeBound

omit [∀ (x : X), IsAlgClosed (Ω x)] in
theorem EvaluationModel.tuple_route_large (p : ℕ) (x : X) [CharP (Ω x) p] :
    sectorTupleRouteBound d < p :=
  (EvaluationModel.prime_eq (model := model) p x) ▸ (model x).model.conditions.tupleRouteBound

omit [∀ (x : X), IsAlgClosed (Ω x)] in
theorem EvaluationModel.tuple_line_width (p : ℕ) (x : X) [CharP (Ω x) p] :
    sectorTupleWidth d < p := by
  have bound := EvaluationModel.tuple_route_large (model := model) p x
  exact (max_lt_iff.mp (max_lt_iff.mp bound).2).1

omit [∀ (x : X), IsAlgClosed (Ω x)] in
theorem EvaluationModel.tuple_prefix_width (p : ℕ) (x : X) [CharP (Ω x) p] :
    d ^ 2 * (max (d ^ 2) (sectorTupleWidth d)) ^ 4 < p := by
  have bound := EvaluationModel.tuple_route_large (model := model) p x
  exact (max_lt_iff.mp (max_lt_iff.mp bound).2).2

omit [∀ (x : X), IsAlgClosed (Ω x)] in
theorem EvaluationModel.route_width (p : ℕ) (x : X) [CharP (Ω x) p] :
    max 1 (d * d) < p ∧ d * d * d ^ 4 < p := by
  have positive : 0 < d := Fintype.card_pos
  have square : d ^ 2 ≤ d ^ 10 := Nat.pow_le_pow_right positive (by decide)
  have six : d ^ 6 ≤ d ^ 10 := Nat.pow_le_pow_right positive (by decide)
  have one : 1 ≤ d ^ 10 := Nat.pow_pos positive
  have bound := EvaluationModel.route_large (model := model) p x
  constructor
  · exact (max_le (one) (by simpa only [pow_two] using square)).trans_lt bound
  · exact lt_of_le_of_lt (by simpa only [← pow_two,← pow_add] using six) bound

omit [∀ (x : X), IsAlgClosed (Ω x)] in
theorem EvaluationModel.route_box_width (p : ℕ) (x : X) [CharP (Ω x) p] :
    d * d * (d * d) ^ 4 < p := by
  have bound := EvaluationModel.route_large (model := model) p x
  simpa only [← pow_two,← pow_mul,← pow_add] using bound

omit [∀ (x : X), IsAlgClosed (Ω x)] in
theorem EvaluationModel.line_width (p : ℕ) (x : X) [CharP (Ω x) p] :
    max 1 (d * d ^ 2) < p := by
  have positive : 0 < d := Fintype.card_pos
  have cube : d ^ 3 ≤ d ^ 10 := Nat.pow_le_pow_right positive (by decide)
  have one : 1 ≤ d ^ 10 := Nat.pow_pos positive
  exact (max_le one (by simpa only [pow_succ, pow_two, Nat.mul_comm] using cube)).trans_lt
    (EvaluationModel.route_large (model := model) p x)

end

variable {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x} (heads : TerminalProjectors (l := l) model scan θ)
  (p : X → ℕ)
  (frames : SectorFrames ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst) heads.P)

omit [∀ (x : X), IsAlgClosed (Ω x)] [(x : X) → Fintype (J x)] [(x : X) → DecidableEq (J x)] in
theorem TerminalProjectors.alphabet_positive (live : ∀ x,(S x).live) :
    ∀ a,0 < (Data.TerminalAlphabet.labels heads.P a).length :=
  by
    let _ (x : X) : Algebra (S x).K (J x) := inferInstanceAs (Algebra (K x) (J x))
    exact Data.TerminalAlphabet.labels_positive heads.P (fun x a => scan.active x (a,false))
      (fun x a => heads.total ⟨x,a⟩) (fun x a => (scan.active_range x (a,false)).1) live

variable [∀ x,CharP (J x) (p x)]

structure LiveRouted {w q a : ℕ} {k : Type} [Field k] (P : Panel w)
    (frame : P.choice → Option (Block P.wire k q a)) where
  base : P.row
  count : ℕ
  conditions : Fin count → Constraint P.S.D

def LiveRouted.routed {w q a : ℕ} {k : Type} [Field k] {P : Panel w}
    {frame : P.choice → Option (Block P.wire k q a)} (C : LiveRouted P frame) :
    Routed w k q a := ⟨P,C.base,C.count,C.conditions,frame⟩

set_option genSizeOf false in
set_option genInjectivity false in
/-- A terminal program can use a further common extension for its
register coordinates. An empty prefix alphabet forces every block to
vanish, before any base row for the sweeps is needed. -/
structure TerminalContraction where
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
  route : ∀ x : {x // (panel x).batch.inhabited}, LiveRouted (panel x.val) (blocks x.val)
  program : Routing.Program (fun x : {x // (panel x).batch.inhabited} => enc x.val)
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

attribute [instance] TerminalContraction.fieldOps TerminalContraction.fieldSize
  TerminalContraction.fieldEq TerminalContraction.fieldAlg TerminalContraction.fieldChar

omit [∀ (x : X), IsAlgClosed (Ω x)] [(x : X) → Fintype (J x)] [(x : X) → DecidableEq (J x)] [∀ (x : X), CharP (J x) (p x)] in
theorem TerminalContraction.value (C : TerminalContraction heads p frames)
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
/-- Compose the two compiled queries with the complete register and
cycle blocks. Run the sweeps on cases with a base prefix row. -/
theorem TerminalContraction.ofBlocks
    {Q : X → Type} [∀ x,Field (Q x)] [∀ x,Fintype (Q x)] [∀ x,DecidableEq (Q x)]
    [∀ x,Algebra (J x) (Q x)] [∀ x,CharP (Q x) (p x)]
    {q : Index Q} (extension : Extension.Indexed enc l q)
    {w a m : ℕ} {P : X → Panel w}
    (B : ∀ x,(P x).choice → Option (Block (P x).wire (Q x) d a))
    (presented : Presented enc P m) (blocks : Blocks enc (fun x => (P x).U) (fun x => (P x).V) q B)
    (localData : ∀ x : {x // (P x).batch.inhabited}, LiveRouted (P x.val) (B x.val))
    (base : Tape (fun x : {x // (P x).batch.inhabited} => enc x.val)
      (fun x => (P x.val).S.row) (fun x => (localData x).base))
    (conditions : Constraints (fun x : {x // (P x).batch.inhabited} => enc x.val)
      (fun x => (P x.val).S) (fun x => (localData x).conditions))
    (good : ∀ x,(localData x).routed.Good) (large : ∀ x,w < p x)
    (clear : ∀ x a,(∑ j,Block.lines (B x a) j) ≠ 0 →
      (Block.clear (B x a) ↔ ∀ j,((P x).batch.trial j).accepts a))
    (name : ∀ x,(P x).choice ↪ ((S x).C → Fin d))
    (cover : ∀ x q,(∀ a,heads.P ⟨x,a⟩ (q a) ≠ 0) → q ∈ Set.range (name x))
    (exactBlock : ∀ x j,Block.contraction (B x j) =
      algebraMap (J x) (Q x) ((S x).terminalSectorValue (algebraMap (K x) (J x))
        (fun a => frames.U ⟨x,a⟩) (fun a => frames.V ⟨x,a⟩) (name x j))) :
    Nonempty (TerminalContraction heads p frames) := by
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
    program := ⟨presented.read Subtype.val (.identity _),base,conditions,?_⟩
    good := good
    small := large
    clear := clear
    name := name
    cover := cover
    exactBlock := exactBlock }⟩
  exact ⟨fun r v hr hv => blocks.active (Subtype.val ∘ r) v hr hv,
    fun r v t hr hv ht => blocks.data (Subtype.val ∘ r) v t hr hv ht⟩

/-- A machine built using a joint frame also satisfies the specification
in any other reciprocal frame for these projectors. No program or label changes. -/
def TerminalContraction.reframe (C : TerminalContraction heads p frames)
    (F' : SectorFrames ((Data.wireIndex S).inspect enc) (l.pull Sigma.fst) heads.P) :
    TerminalContraction heads p F' where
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
theorem TerminalContraction.frame_iff
    (F' : SectorFrames ((Data.wireIndex S).inspect enc) (l.pull Sigma.fst) heads.P) :
    Nonempty (TerminalContraction heads p frames) ↔ Nonempty (TerminalContraction heads p F') :=
  ⟨fun ⟨C⟩ => ⟨TerminalContraction.reframe heads p frames C F'⟩,
   fun ⟨C⟩ => ⟨TerminalContraction.reframe heads p F' C frames⟩⟩

end Holant.Oracle.Modular

namespace Holant.Oracle.Modular.UniformNormalMenus
open Channel.Filtration Integral Pauli Oracle.Chart
open scoped Classical

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Integral.Model F} {b : ℕ} {M N : FiniteForm.Menu} {E : Set ℂ}

/-- The terminal stage works on the numerical end pages, the original
input tape and a book certifying the same model. -/
def RunsBookedTerminal : Prop :=
  ∀ {X : Type} {enc : X → Word} {G : X → Instance F} (p : X → ℕ)
    {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
    [∀ x,Fact (p x).Prime] [∀ x,CharP (K x) (p x)]
    [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)] [∀ x,IsAlgClosed (Ω x)] [∀ x,CharP (Ω x) (p x)]
    [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,DecidableEq (J x)] [∀ x,Algebra (K x) (J x)]
    [∀ x,CharP (J x) (p x)]
    {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
    {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
    (m : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M)
      (L := bookPalette D b M N) (E := bookExclusions D b M N E) (z x).2)
    (_book : ∀ x,NormalBook (m x).model)
    (_orbit : ∀ x,(m x).BookOrbit)
    (scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) m)
    {θ : ∀ x,J x →ₐ[K x] Ω x}
    (heads : TerminalProjectors (l := l) m scan θ),
    let S := fun x => (start T (ρ x) (e.slot x) i₀ (G x)).loadState (z x)
    ∀ _frame : SectorFrames ((Data.wireIndex S).inspect enc) (l.pull Sigma.fst) heads.P,
      Data.InputData enc S → Extension.Indexed enc e l →
      Computes enc (fun x => Encoding.input (G x)) → Counts enc p →
      (∀ x,(S x).live) → (∀ x,¬(S x).PortProduct) →
      l.Val enc (fun x => algebraMap (K x) (J x) ((S x).value))

omit [Nonempty D] in
private theorem closed_reindex {k C : Type} [Field k] [Fintype C]
    {A B : DecidableEq C} {f : Packed.Tensor k C D}
    (h : @Packed.Closed k C D _ _ A _ _ f) : @Packed.Closed k C D _ _ B _ _ f := by
  cases Subsingleton.elim A B
  exact h

theorem RunsBookedTerminal.onLiveWhen (arity : ∀ i : F.Label,F.degree i ≤ b)
    (run : RunsBookedTerminal (T := T) (b := b) (M := M) (N := N) (E := E)) :
    OnLiveWhen T (NormalizesLive T (BookedNormal (b := b) (M := M) (J := N) (E := E)))
      (fun s => ¬s.PortProduct) := by
  intro X enc G p K prime field count dec char ρ e i₀ z input primeRead data vertices good reduced live needs R rLive rPhysical
  let S := fun x => (start T (ρ x) (e.slot x) i₀ (G x)).loadState (z x)
  let d := Fintype.card D
  have hLive : ∀ x,(S x).live := live
  have closed : ∀ x,Packed.Closed (Physical.pack (S x).pin (S x).table) :=
    fun x => closed_reindex (reduced x).closed
  choose Ω fΩ clΩ cΩ algΩ model hb using fun x =>
    ((good x) (ρ x) (z x).2 (reduced x) (live x)).booked_evaluation_model (live x)
  let _ : ∀ x,Field (Ω x) := fΩ
  let _ : ∀ x,IsAlgClosed (Ω x) := clΩ
  let _ : ∀ x,CharP (Ω x) (p x) := cΩ
  let _ : ∀ x,Algebra (K x) (Ω x) := algΩ
  let book : ∀ x,NormalBook (model x).model := fun x => Classical.choice (hb x).1
  obtain ⟨scan⟩ := scan_from_input (T := T) (G := G) (ρ := ρ) (e := e) (i₀ := i₀) (z := z) model p input data arity hLive closed
  suffices value : e.Val enc (fun x => (S x).value) by
    refine value.cong fun x => ?_
    simp only [S,Data.value,Data.loadState,start,Packed.contract]
    congr 1
    exact congrArg (@Fintype.elems _) (Subsingleton.elim _ _)
  apply Extension.enlarge (K := K) (e := e) p data.ops d.factorial (Nat.factorial_pos d)
  intro J fld size equality alg cp l extension degree
  let θ (x : X) : J x →ₐ[K x] Ω x := IsAlgClosed.lift
  obtain ⟨heads⟩ := TerminalScan.read_heads model scan extension θ (fun x => by rw [degree])
  obtain ⟨frames⟩ := SectorFrames.recover
    (extension.field.read Sigma.fst (Data.wireIndex S).origin) heads.pRead heads.padded
  exact run (G := G) (ρ := ρ) (e := e) (i₀ := i₀) (z := z) p model book (fun x => (hb x).2) scan heads frames data extension input primeRead hLive needs

end Holant.Oracle.Modular.UniformNormalMenus
