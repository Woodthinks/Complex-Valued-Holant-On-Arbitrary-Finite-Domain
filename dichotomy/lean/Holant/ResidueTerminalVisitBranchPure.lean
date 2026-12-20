import Holant.ResidueTerminalVisitNumericalBond
import Holant.ResidueTerminalVisitFullKeys
import Holant.MachineTerminalPortPureKey
import Holant.MachineRouteSlotRetype

/-! Compile a pure fixed-shape visit from the actual native coefficient
column, its computed reciprocal and the same physical endpoint slots. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Channel.Filtration.Physical Oracle.Chart Oracle.Chart.Transfer
  Oracle.Transfer Oracle.Tour Oracle.Book Many.Restart Pauli
open scoped Classical
open Oracle.Chart.Weyl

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
local instance branchPureAlgebra (x : X) : Algebra (S x).K (J x) := inferInstanceAs (Algebra (K x) (J x))
local instance : NeZero d := ⟨Fintype.card_ne_zero⟩

variable (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst)
  heads.P heads.guardedSlot)

namespace VisitBranch

variable [∀ x,Algebra (J x) (Ω x)] [∀ x,IsScalarTower (K x) (J x) (Ω x)]
  (t : Oracle.Sizes × (ℕ × ℕ × ℕ × ℕ))
local notation "Y" => (Input heads joint t)
section
local notation "q" => (fun y : Y => y.val.val.val)
local notation "src" => (fun y : Y => code (q y))
local notation "root" => (fun y : Y => (q y).origin)
local notation "site" => (fun y : Y => ((S (root y)).formalIncidence (q y).start).1)
local notation "up" => (fun w : Data.HeadRequest (S ∘ root) => (⟨root w.1,w.2⟩ : Data.HeadRequest S))

variable (i j : Axis (D := D) t) (different : i ≠ j) (align : Letter (D := D) t i ≃ Letter (D := D) t j)

local instance letterNonemptyPure : ∀ i : Axis (D := D) t,Nonempty (Letter (D := D) t i) :=
  fun _ => ⟨⟨0,lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩⟩

abbrev PureInput := {y : Y // heads.visitCompressedLive joint (q y) ∧ heads.visitNumericalBond joint (q y)}
local notation "Z" => (PureInput heads joint t)
local notation "r" => (Subtype.val : Z → Y)
local notation "base" => (fun z : Z => root z.val)
local notation "enc'" => (fun z : Z => src z.val)
local notation "site'" => (fun z : Z => site z.val)
local notation "up'" => (fun w : Data.HeadRequest (S ∘ base) => (⟨base w.1,w.2⟩ : Data.HeadRequest S))

omit [(x : X) → Fintype (J x)] [∀ (x : X), IsScalarTower (K x) (J x) (Ω x)] [(x : X) → Algebra (J x) (Ω x)] in
theorem pureFrameAccess : Computes ((Data.wireIndex (S ∘ base)).inspect enc')
    (fun w => (Data.wireIndex S).inspect enc (up' w)) :=
  (Data.wireIndex S).call
    ((Data.TerminalAlphabet.visitRequest_origin.read (q ∘ r) (show Computes enc' enc' from .identity _)).read Sigma.fst
      (Data.wireIndex (S ∘ base)).origin)
    (Data.wireIndex (S ∘ base)).element

local notation "native" => (fun z : Z => nativeKet heads joint t z.val)

omit [(x : X) → Fintype (J x)] [∀ (x : X), IsScalarTower (K x) (J x) (Ω x)] in
/-- Once the physical product gauge and its paired inverse are supplied,
the selected numerical column and its inverse are produced by the
terminal coefficient oracle itself. -/
theorem pure_key_read (data : Data.InputData enc S)
    (ops : l.RingOps false (fun _ => True) enc)
    (extension : Extension.Indexed enc (Data.order S) l)
    (U Uinv : ∀ z : Z,∀ k : Axis (D := D) t,Matrix (Letter (D := D) t k) (Letter (D := D) t k) (Ω (base z)))
    (inverse : ∀ z k,U z k * Uinv z k = 1 ∧ Uinv z k * U z k = 1)
    (g : ∀ z : Z,Config (D := D) t → Ω (base z))
    (B : ∀ z : Z,Matrix (Letter (D := D) t i) (Letter (D := D) t j) (Ω (base z)))
    (Bback : ∀ z : Z,Matrix (Letter (D := D) t i) (Letter (D := D) t i) (Ω (base z)))
    (paired : ∀ z,(B z).submatrix id align * Bback z = 1 ∧ Bback z * (B z).submatrix id align = 1)
    (pivotWord : Z → Config (D := D) t) (pivot : ∀ z,B z (pivotWord z i) (pivotWord z j) ≠ 0)
    (cut : ∀ z (x y : Config (D := D) t),(∀ k,k ≠ i → k ≠ j → x k = y k) →
      g z x * B z (y i) (y j) = g z y * B z (x i) (x j))
    (table : ∀ z,∃ c : Ω (base z),algebraMap (J (base z)) (Ω (base z)) ∘ native z =
      c • (kron (U z) *ᵥ g z))
    (s : ∀ z : Z,SlotLift (Data.routeProjector heads.routeTable (Sites.Selection.matrixAlphabet D)
        (base z) (q z.val).start (visitSource (q z.val))) (Letter (D := D) t i))
    (tgt : ∀ z : Z,SlotLift (Data.routeProjector heads.routeTable (Sites.Selection.matrixAlphabet D)
        (base z) (q z.val).finish (visitTarget (q z.val))) (Letter (D := D) t i))
    (su : MatRead enc' (l.pull base) (fun z => (s z).U))
    (sv : MatRead enc' (l.pull base) (fun z => (s z).V))
    (tu : MatRead enc' (l.pull base) (fun z => (tgt z).U))
    (tv : MatRead enc' (l.pull base) (fun z => (tgt z).V)) :
    ∃ (z : Z → PairRest (D := Letter (D := D) t) i j)
      (N : ∀ x : Z,Matrix (Letter (D := D) t i) (Letter (D := D) t i) (J (base x))),
      (∀ x,let R := (readPairColumn i j different (native x) (z x)).submatrix id align
        R * N x = 1 ∧ N x * R = 1) ∧
      (∀ x, ∃ c : Ω (base x), c ≠ 0 ∧
        (readPairColumn i j different (native x) (z x)).map
          (algebraMap (J (base x)) (Ω (base x))) = c • (U x i * B x * (U x j)ᵀ)) ∧
      Keys enc' (l.pull base) (fun x =>
        let R := (readPairColumn i j different (native x) (z x)).submatrix id align
        (visitSource (q x.val),visitTarget (q x.val),ClassicalSum.Cycle.Transition.C
          ((s x).bridge (tgt x) R (N x)) ((tgt x).bridge (s x) (N x) R))) := by
  have origin : Computes enc' (fun z => enc (base z)) :=
    Data.TerminalAlphabet.visitRequest_origin.read (q ∘ r) (show Computes enc' enc' from .identity _)
  let data' := data.read base origin
  have node := (visit_node data).read (q ∘ r) (show Computes enc' enc' from .identity _)
  have labels := (Data.TerminalAlphabet.visitRequest_fixed_labels data).read (q ∘ r) (show Computes enc' enc' from .identity _)
  have letter (word : Config (D := D) t) := (letters_read heads joint t data word).read r (show Computes enc' enc' from .identity _)
  have live (z : Z) : native z ≠ 0 := nativeKet_live heads joint t z.val z.property.1
  have hs := (visit_source_read data).read (q ∘ r) (show Computes enc' enc' from .identity _)
  have ht := (visit_target_read data).read (q ∘ r) (show Computes enc' enc' from .identity _)
  have p := (heads.visit_source_projector data ops).read (q ∘ r) (show Computes enc' enc' from .identity _)
  have q' := (heads.visit_target_projector data ops).read (q ∘ r) (show Computes enc' enc' from .identity _)
  let _ : NeZero (Fintype.card (D × D)) := ⟨Fintype.card_ne_zero⟩
  have redecide {A K₀ : Type} [Field K₀] [Fintype A]
      {da db : DecidableEq A} {R T : Matrix A A K₀}
      (h : (let _ := da; R * T = 1 ∧ T * R = 1)) :
      (let _ := db; R * T = 1 ∧ T * R = 1) := by
    have e : da = db := Subsingleton.elim _ _
    cases e
    exact h
  obtain ⟨zcol,N,inv,pairValue,computed⟩ := @Data.InputData.read_terminal_port_pure_key
    Z D (Axis (D := D) t) _ _ _ _ (Letter (D := D) t) _ _
    enc' (fun z => S (base z)) (fun z => J (base z)) (fun z => Ω (base z))
    (fun _ => inferInstance) (fun _ => inferInstance) (fun _ => inferInstance)
    (fun _ => inferInstance) (l.pull base) d (Fintype.card (D × D)) _ _
    (fun w => heads.P (up' w))
    (joint.sectors.read up' (pureFrameAccess heads joint t))
    site' (fun z => (q z.val).labels) (fun z => letters heads joint t z.val)
    i j different align data' (extension.read base origin) node labels letter live U Uinv (fun a b => redecide (inverse a b)) g B Bback
    (fun a => redecide (paired a)) pivotWord pivot cut table
    (fun z => Data.routeProjector heads.routeTable (Sites.Selection.matrixAlphabet D)
      (base z) (q z.val).start (visitSource (q z.val)))
    (fun z => Data.routeProjector heads.routeTable (Sites.Selection.matrixAlphabet D)
      (base z) (q z.val).finish (visitTarget (q z.val)))
    s tgt (fun z => visitSource (q z.val)) (fun z => visitTarget (q z.val))
    hs ht p q' su sv tu tv
  exact ⟨zcol,N,fun z => redecide (inv z),pairValue,computed⟩

end

omit [(x : X) → Fintype (J x)] [∀ (x : X), IsScalarTower (K x) (J x) (Ω x)] [(x : X) → Algebra (J x) (Ω x)] in
/-- Reassemble the actual pure keys from the independently compiled
fixed-shape branches, preserving the selected key on every request. -/
theorem compiled_from_branch_keys (data : Data.InputData enc S)
    (ops : l.RingOps false (fun _ => True) enc)
    (extension : Extension.Indexed enc (Data.order S) l) {m : ℕ}
    (arity : ∀ x v,Fintype.card ((S x).I v) ≤ m)
    (key : ∀ t,∀ z : PureInput heads joint t,
      Key d (Fintype.card (D × D)) (J z.val.val.val.val.origin))
    (read : ∀ t,Keys (fun z : PureInput heads joint t => code z.val.val.val.val)
      (l.pull (fun z => z.val.val.val.val.origin)) (key t)) :
    ∃ selected : ∀ q : heads.VisitPure (heads.visitCompressedLive joint) (heads.visitNumericalBond joint),
      Key d (Fintype.card (D × D)) (J (q).val.origin),
      Tape code (fun q => Tape.opt (keyCode (l.scalar (q).origin)))
        (heads.visitCompiled (heads.visitCompressedLive joint) (heads.visitNumericalBond joint) selected) := by
  let pure := heads.visitNumericalBond joint
  let shape := heads.pureFullShape joint pure
  let branch (t) (q : {q : heads.VisitPure (heads.visitCompressedLive joint) pure // shape q = t}) :
      PureInput heads joint t :=
    ⟨⟨heads.pureActiveLive joint pure (q).val,(q).property⟩,⟨(q).val.property.1.2,(q).val.property.2⟩⟩
  let out t q := key t (branch t q)
  have take (t) : Keys (fun q : {q : heads.VisitPure (heads.visitCompressedLive joint) pure // shape q = t} =>
      code (q).val.val) (l.pull (fun q => (q).val.val.origin)) (out t) :=
    (read t).read (branch t) (.identity _)
  obtain ⟨selected,h,_⟩ := heads.visit_compiled_from_full_shapes joint data ops extension arity pure
    (heads.visit_numerical_bond_read joint data ops extension arity) out take
  exact ⟨selected,h⟩
end VisitBranch
end Holant.Oracle.Modular.TerminalProjectors
