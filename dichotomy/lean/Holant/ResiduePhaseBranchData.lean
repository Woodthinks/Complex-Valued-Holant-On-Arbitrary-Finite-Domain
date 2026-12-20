import Holant.ProofSharing
import Holant.MachineRegisteredDispatchShape
import Holant.ResidueTerminalVisitExpandedGauge
import Holant.ResiduePhaseStampSelected
import Holant.ResiduePhasePureGauge
import Holant.ResidueSeedDimension
import Holant.ResiduePhaseNumberedStep
import Holant.ResidueTerminalTraceAt

/-! Produce the fixed-shape pure key from the actual joint frame, actual
physical row, same-place pair inverse and both route endpoint slots. -/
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
attribute [local instance] VisitBranch.letterNonempty branchPureAlgebra
open Oracle.Transfer UniformNormalMenus

variable [∀ x,Algebra (J x) (Ω x)]
  (agree : ∀ x,(algebraMap (J x) (Ω x)) = (θ x).toRingHom)
  (book : ∀ x,NormalBook (model x).model)
  (large : ∀ x,(Fintype.card D) ^ 2 < p x)
  (t : Oracle.Sizes × (ℕ × ℕ × ℕ × ℕ))

local notation "Z" => (PureInput heads joint t)
local notation "visitOf" => (fun z : Z => z.val.val.val.val)
local notation "root" => (fun z : Z => (visitOf z).origin)
local notation "source" => (fun z : Z => code (visitOf z))

private theorem select_expansions {I : Type} {A B C : I → Type}
    {R : ∀ i, A i → B i → C i → Prop}
    (point : ∀ i, ∃ a b c,R i a b c) :
    ∃ a : ∀ i, A i, ∃ b : ∀ i, B i, ∃ c : ∀ i, C i, ∀ i, R i (a i) (b i) (c i) := by
  choose a b c ok using point
  exact ⟨a,b,c,ok⟩

include agree book large

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 3200000 in
/-- Use one oriented pair and one identification of its two letters over the whole shape.
The physical witnesses returned at the end are the ones used to read the key. -/
private theorem actual_pure_key_at (first : Input heads joint t)
    (align : Letter (D := D) t (sourceAxis heads joint t first) ≃
      Letter (D := D) t (targetAxis heads joint t first))
    (data : Data.InputData enc S)
    (ops : l.RingOps false (fun _ => True) enc)
    (extension : Extension.Indexed enc (Data.order S) l) :
    FixedKeys heads joint large t := by
  as_shared_lemma =>
    let i := sourceAxis heads joint t first
    let j := targetAxis heads joint t first
    have different : i ≠ j := axes_ne heads joint t first
    refine (selected_stamps heads joint book large t first align).elim fun a ha =>
      ha.elim fun base selected => ?_
    have pivot (z : Z) := (selected z).1
    have cut (z : Z) := (selected z).2
    have small (x : X) : d < p x :=
      (Nat.le_self_pow (by decide : 2 ≠ 0) d).trans_lt (large x)
    have gauge (z : Z) := expand_at_pure_visit heads joint large t z (a z).row (a z).labels
    refine (select_expansions gauge).elim fun c hc' => hc'.elim fun U hU =>
      hU.elim fun Uinv gaugeCert => ?_
    have hc (z : Z) := (gaugeCert z).1
    have inverse (z : Z) := (gaugeCert z).2.1
    have table (z : Z) := (gaugeCert z).2.2.1
    let sourceSlot' := sourceSlot heads joint t first small
    let targetSlot' := targetSlot heads joint t first small
    let targetAligned (z : Z) := (targetSlot' z.val).retype align
    have sourceRead := sourceSlot_read heads joint t first small data ops
    have targetRead := targetSlot_read heads joint t first small data ops
    have restrict : Computes source source := .identity _
    have su : MatRead source (l.pull root) (fun z => (sourceSlot' z.val).U) :=
      sourceRead.1.read (fun z : Z => z.val) restrict
    have sv : MatRead source (l.pull root) (fun z => (sourceSlot' z.val).V) :=
      sourceRead.2.read (fun z : Z => z.val) restrict
    have tu : MatRead source (l.pull root) (fun z => (targetAligned z).U) :=
      fun a b => (targetRead.1 a ((align.prodCongr align) b)).read (fun z : Z => z.val) restrict
    have tv : MatRead source (l.pull root) (fun z => (targetAligned z).V) :=
      fun a b => (targetRead.2 ((align.prodCongr align) a) b).read (fun z : Z => z.val) restrict
    have observe := pure_key_read heads joint t (sourceAxis heads joint t first)
      (targetAxis heads joint t first) different align data ops extension
    have observeGauge := observe U Uinv inverse (fun z : Z => fun y : Config (D := D) t =>
      Descent.reduce (model ((z.val.val.val.val).origin)).model.place (model ((z.val.val.val.val).origin)).model.actualPrimal
        (((S ((z.val.val.val.val).origin)).formalIncidence (z.val.val.val.val).start).1)
        ((model ((z.val.val.val.val).origin)).model.placement.viewed.word
          (((S ((z.val.val.val.val).origin)).formalIncidence (z.val.val.val.val).start).1) (a z).row
          ((physicalRowEquiv heads joint t z.val (a z).row (a z).labels (large ((z.val.val.val.val).origin))).symm y)))
    have observePair := observeGauge (fun z => (a z).pair) (fun z => (a z).pairBack)
      (fun z => (a z).pairInverse) base pivot
    have observeCut := observePair (by with_reducible exact cut)
    have lifted (z : Z) : algebraMap (J (root z)) (Ω (root z)) ∘ nativeKet heads joint t z.val =
        fun y => θ (root z) (nativeKet heads joint t z.val y) := by
      rw [agree (root z)]
      rfl
    have measured (z : Z) := (lifted z).trans (table z)
    have observeTable := observeCut (fun z => ⟨c z,by with_reducible exact measured z⟩)
    have columns := observeTable (fun z => sourceSlot' z.val) targetAligned su sv tu tv
    refine columns.elim fun column hc' => hc'.elim fun back cert => ?_
    have paired := cert.1
    have projective := cert.2.1
    refine ⟨_,cert.2.2,?_⟩
    intro z
    let R := (readPairColumn i j different (nativeKet heads joint t z.val) (column z)).submatrix id align
    have room : Fintype.card (Letter (D := D) t i) ^ 2 < p (root z) :=
      (Nat.pow_le_pow_left (VisitBranch.letter_dimension i) 2).trans_lt (large _)
    let s := sourceSlot' z.val
    let v := targetAligned z
    refine ⟨rfl,rfl,?_,?_,?_⟩
    · exact s.numbered_step v room R (back z) (paired z)
    · exact ⟨s.bridge v R (back z),v.bridge s (back z) R,rfl⟩
    · refine ⟨first,different,align,⟨?_⟩⟩
      let stamped : PhysicalPairStamp heads joint large t first align z := by
        with_reducible exact a z
      refine ⟨stamped,c z,U z,Uinv z,hc z,inverse z,?_,?_,column z,back z,?_,?_,?_⟩
      · with_reducible exact table z
      · with_reducible exact (gaugeCert z).2.2.2
      · with_reducible exact paired z
      · with_reducible exact projective z
      · rfl

set_option maxHeartbeats 740000 in
theorem actual_pure_key (inhabited : Nonempty Z) (data : Data.InputData enc S)
    (ops : l.RingOps false (fun _ => True) enc)
    (extension : Extension.Indexed enc (Data.order S) l) :
    FixedKeys heads joint large t := by
  let sample : Z := Classical.choice inhabited
  let first := sample.val
  exact actual_pure_key_at heads joint agree book large t first
    (Classical.choice (letters_of_pure heads joint t sample)) data ops extension

end VisitBranch
end Holant.Oracle.Modular.TerminalProjectors
