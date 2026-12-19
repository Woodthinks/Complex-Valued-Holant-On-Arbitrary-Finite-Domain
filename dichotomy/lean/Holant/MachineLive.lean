import Holant.PackedZero
import Holant.ListedLive
import Holant.MachinePointSupport
import Holant.WholeValue

/-!
# Nonzero instances at the characteristic-zero / residue interface

One polynomial-time test discards all vanishing packed products.
On the remaining inputs take any algebraic balanced representative.
Its coordinates are used only in the correctness argument.
-/
set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Modular
open Integral Channel.Filtration Book
open scoped Classical
variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] {F : Alphabet D}
variable (T : Model F) (good : Instance F → ℕ → Prop)

def OnLiveWhen (needsEvaluation : Data D → Prop) : Prop :=
  ∀ {X : Type} (enc : X → Word) (H : X → Instance F) (p : X → ℕ) (K : X → Type)
    [∀ x, Fact (p x).Prime] [∀ x, Field (K x)] [∀ x, Fintype (K x)]
    [∀ x, DecidableEq (K x)] [∀ x, CharP (K x) (p x)]
    (φ : ∀ x, AdjoinRoot T.poly →+* K x) (e : Oracle.Index K) (i : D)
    (z : ∀ x, (start T (φ x) (e.slot x) i (H x)).State),
    Computes enc (fun x => Encoding.input (H x)) → Counts enc p →
    Data.InputData enc (fun x => (start T (φ x) (e.slot x) i (H x)).loadState (z x)) →
    (∀ x, 0 < (H x).vertices) → (∀ x, good (H x) (p x)) →
    (∀ x, Reduced T (φ x) (H x) (z x).2) →
    (∀ x, Physical.pack (Many.ends (H x)) (z x).2 ≠ 0) →
    (∀ x, needsEvaluation ((start T (φ x) (e.slot x) i (H x)).loadState (z x))) →
    ∀ R : ∀ x, Many.Representative (H x), (∀ x, (R x).val ≠ 0) →
    (∀ x, Pauli.Physical (Many.start (R x).val)) →
    e.Val enc (fun x => Packed.contract (Physical.pack (Many.ends (H x)) (z x).2))

def OnLive : Prop :=
  ∀ {X : Type} (enc : X → Word) (H : X → Instance F) (p : X → ℕ) (K : X → Type)
    [∀ x, Fact (p x).Prime] [∀ x, Field (K x)] [∀ x, Fintype (K x)]
    [∀ x, DecidableEq (K x)] [∀ x, CharP (K x) (p x)]
    (φ : ∀ x, AdjoinRoot T.poly →+* K x) (e : Oracle.Index K) (i : D)
    (z : ∀ x, (start T (φ x) (e.slot x) i (H x)).State),
    Computes enc (fun x => Encoding.input (H x)) → Counts enc p →
    Data.InputData enc (fun x => (start T (φ x) (e.slot x) i (H x)).loadState (z x)) →
    (∀ x, 0 < (H x).vertices) → (∀ x, good (H x) (p x)) →
    (∀ x, Reduced T (φ x) (H x) (z x).2) →
    (∀ x, Physical.pack (Many.ends (H x)) (z x).2 ≠ 0) →
    ∀ R : ∀ x, Many.Representative (H x), (∀ x, (R x).val ≠ 0) →
    (∀ x, Pauli.Physical (Many.start (R x).val)) →
    e.Val enc (fun x => Packed.contract (Physical.pack (Many.ends (H x)) (z x).2))

variable {T good}

set_option maxHeartbeats 900000 in
omit [Nonempty D] in
theorem OnLiveWhen.onLive (h : OnLiveWhen T good (fun d => ¬d.PointSupport)) : OnLive T good := by
  intro X enc H p K prime fld ft de char φ e i z hi hp hd hn hg hr hl R hR hP
  let S := fun x => (start T (φ x) (e.slot x) i (H x)).loadState (z x)
  let U := {x // ¬(S x).PointSupport}
  let r : U → X := Subtype.val
  refine Oracle.Index.Item.cases _ hd.pointSupport ?_ ?_
  · let Y := {x // (S x).PointSupport}
    let d := hd.again (Subtype.val : Y → X) (.identity _)
    let : ∀ y : Y, DecidableEq (S y.val).C := fun y => wireEq (H y.val)
    refine Oracle.Index.Item.cong
      (d.pointSupport_value (fun y => (hr y.val).closed) Subtype.property) ?_
    intro y
    simp only [Data.value, Data.loadState, start, Packed.contract]
    congr 1
    exact congrArg (@Fintype.elems _) (Subsingleton.elim _ _)
  · exact h (fun y => enc (r y)) (H ∘ r) (fun y => p (r y)) (fun y => K (r y)) (fun y => φ (r y))
      (e.pull r) i (fun y => z (r y)) (hi.read r (.identity _)) (hp.read r (.identity _))
      (hd.again r (.identity _)) (fun y => hn (r y)) (fun y => hg (r y)) (fun y => hr (r y))
      (fun y => hl (r y)) Subtype.property (fun y => R (r y)) (fun y => hR (r y)) (fun y => hP (r y))

set_option maxHeartbeats 600000 in
omit [Nonempty D] in
theorem OnLive.closed (h : OnLive T good) (w : Many.Whole F) : OnClosed T good := by
  intro X enc H p K prime fld ft de char φ e i z hi hp hd hn hg hr
  let S := fun x => (start T (φ x) (e.slot x) i (H x)).loadState (z x)
  let Y := {x // (S x).live}
  let r := fun y : Y => y.val
  let R := fun y : Y => Classical.choice (Many.representative_exists (H (r y)))
  refine Oracle.Index.Item.cases _ hd.live ?_ ?_
  · exact h (fun y => enc (r y)) (H ∘ r) (fun y => p (r y)) (fun y => K (r y)) (fun y => φ (r y))
      (e.pull r) i (fun y => z (r y)) (hi.read r (.identity _)) (hp.read r (.identity _))
      (hd.again r (.identity _)) (fun y => hn (r y)) (fun y => hg (r y))
      (fun y => hr (r y)) (fun y => y.property) R
      (fun y => (hr (r y)).nonzero y.property (R y)) (fun y => w _ (R y))
  · apply (hd.ops.zero.read Subtype.val (.identity _)).cong
    intro y
    have hy : Physical.pack (Many.ends (H y.val)) (z y.val).2 = 0 :=
      not_not.mp y.property
    have zero : Packed.contract (0 : Packed.Tensor (K y.val) (Many.Color (H y.val)) D) = 0 :=
      by simp [Packed.contract]
    exact ((congrArg Packed.contract hy).trans zero).symm

theorem OnLive.easy (s : LP.Solver) (h : OnLive T good) (w : Many.Whole F)
    (hs : Sparse good) : Easy F :=
  OnClosed.easy s (OnLive.closed h w) hs

end Holant.Oracle.Modular
