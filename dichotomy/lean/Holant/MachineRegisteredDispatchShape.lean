import Holant.ResidueTerminalVisitFullKeys
import Holant.ResidueTerminalTraceAt

/-! A key is dispatched at the shape carried by its actual input. This
choice keeps both the coordinate-dependent witness and the exact matrix. -/
set_option autoImplicit false
set_option quotPrecheck false
noncomputable section

namespace Holant.Oracle.Transfer
variable {X A : Type} {K : X → Type} {enc : X → Word} {e : Index K} {b d : ℕ}

theorem keys_on_diagonal {shape : X → A} (known : Tests enc shape)
    (key : ∀ t,∀ x : {x // shape x = t},Key b d (K x.val))
    (read : ∀ t,Keys (fun x : {x // shape x = t} => enc x.val) (e.pull Subtype.val) (key t)) :
    Keys enc e (fun x => key (shape x) ⟨x,rfl⟩) := by
  obtain ⟨k,readK,eq⟩ := keys_from_known_shape (e := e) known key read
  exact readK.cong fun x => eq (shape x) ⟨x,rfl⟩

end Holant.Oracle.Transfer

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel Channel.Filtration Channel.Filtration.Physical
  Oracle.Chart Oracle.Chart.Transfer Oracle.Chart.JointFrame Oracle.Chart.Weyl Oracle.Tour Oracle.Book
  Descent Many.Restart Pauli Pauli.Sites.Selection Change
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Algebra (K x) (J x)]
  {p : X → ℕ} [∀ x,CharP (Ω x) (p x)] [∀ x,CharP (J x) (p x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M N R : FiniteForm.Menu} {period : ℕ} {positive : 0 < period}

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D
local notation "code" => Data.TerminalAlphabet.visitRequestCode («S» := S) (a := d) (b := d) enc

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M) (L := UniformNormalMenus.bookPalette D b M N)
    (E := UniformNormalMenus.bookExclusions D b M N (UniformNormalMenus.coverExclusions D b M N R positive)) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)
  (joint : Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst) heads.P heads.guardedSlot)

namespace VisitBranch
attribute [local instance] VisitBranch.letterNonempty
open Oracle.Transfer UniformNormalMenus

variable [∀ x,Algebra (J x) (Ω x)]
  (large : ∀ x,(Fintype.card D) ^ 2 < p x)
  (t : Oracle.Sizes × (ℕ × ℕ × ℕ × ℕ))

local notation "Z" => (PureInput heads joint t)
local notation "visitOf" => (fun z : Z => z.val.val.val.val)
local notation "root" => (fun z : Z => (visitOf z).origin)
local notation "source" => (fun z : Z => code (visitOf z))
local instance : NeZero d := ⟨Fintype.card_ne_zero⟩

/-- The local certificate includes the physical slice, the transfer
coefficient and its readable numerical key, on a single finite shape. -/
abbrev FixedKeys : Prop :=
    ∃ key : ∀ z : Z,Key d (Fintype.card (D × D)) (J (root z)),
      Keys source (l.pull root) key ∧ ∀ z,
        (key z).1 = visitSource (visitOf z) ∧ (key z).2.1 = visitTarget (visitOf z) ∧
          (∃ M, ClassicalSum.Cycle.Transition.Step
            (Data.routeProjector heads.routeTable (Sites.Selection.matrixAlphabet D)
              (root z) (visitOf z).start (visitSource (visitOf z)))
            (Data.routeProjector heads.routeTable (Sites.Selection.matrixAlphabet D)
              (root z) (visitOf z).finish (visitTarget (visitOf z))) M (key z).2.2 True) ∧
          (∃ M N, key z = (visitSource (visitOf z),visitTarget (visitOf z),
            ClassicalSum.Cycle.Transition.C M N)) ∧
          ∃ (first : Input heads joint t)
            (different : sourceAxis heads joint t first ≠ targetAxis heads joint t first)
            (align : Letter (D := D) t (sourceAxis heads joint t first) ≃ Letter (D := D) t (targetAxis heads joint t first)),
            Nonempty (PureKeyTrace heads joint large (fun x => by
              have pos : 0 < d := Fintype.card_pos
              nlinarith [large x]) t first different align z (key z))

theorem fixed_keys_iff_nonempty :
    FixedKeys heads joint large t ↔ (Nonempty Z → FixedKeys heads joint large t) := by
  refine ⟨fun h _ => h,fun given => ?_⟩
  by_cases h : Nonempty Z
  · exact given h
  · let key : ∀ z : Z,Key d (Fintype.card (D × D)) (J (root z)) :=
      fun z => (h ⟨z⟩).elim
    refine ⟨key,?_,fun z => (h ⟨z⟩).elim⟩
    exact (Builds.const source []).congr (fun z => (h ⟨z⟩).elim)

/-- A single key on every pure request, with both the complete input
tape and the physical certificate of the selected branch. -/
abbrev CompiledKeys : Prop :=
    ∃ selected : ∀ q : heads.VisitPure (heads.visitCompressedLive joint) (heads.visitNumericalBond joint),
      Key d (Fintype.card (D × D)) (J (q).val.origin),
      Keys (fun q : heads.VisitPure (heads.visitCompressedLive joint) (heads.visitNumericalBond joint) =>
        code q.val) (l.pull (fun q => q.val.origin)) selected ∧
      Tape code (fun q => Tape.opt (keyCode (l.scalar (q).origin)))
        (heads.visitCompiled (heads.visitCompressedLive joint) (heads.visitNumericalBond joint) selected) ∧
      ∀ q,(selected q).1 = visitSource (q).val ∧ (selected q).2.1 = visitTarget (q).val ∧
        (∃ M, ClassicalSum.Cycle.Transition.Step
          (Data.routeProjector heads.routeTable (Sites.Selection.matrixAlphabet D)
            (q).val.origin (q).val.start (visitSource (q).val))
          (Data.routeProjector heads.routeTable (Sites.Selection.matrixAlphabet D)
            (q).val.origin (q).val.finish (visitTarget (q).val)) M (selected q).2.2 True) ∧
        (∃ M N, selected q = (visitSource (q).val,visitTarget (q).val,
          ClassicalSum.Cycle.Transition.C M N)) ∧
        PureTraceAt heads joint large q (selected q)

end VisitBranch
end Holant.Oracle.Modular.TerminalProjectors
