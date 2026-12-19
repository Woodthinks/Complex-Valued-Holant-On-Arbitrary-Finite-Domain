import Holant.MachineLine
import Holant.MachineWalk
import Holant.MachineLayout

/-!
# A complete block query from local data

The scalar of a registered tensor is computed by affine-ratio summation;
a line is selected from local coefficient equations. Pure cycles use
matrix multiplication. All choices of coordinate systems may depend on
the physical assignment.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle
open ClassicalSum
attribute [local instance] tupleSort Holant.ClassicalSum.Family.tupleEq

variable {X : Type} {enc : X → Word} {d b : ℕ} {K L : X → Type} [∀ x, Field (K x)]
variable {e : Index K} {c : ∀ x, L x → Word} {u : ∀ x, Block (L x) (K x) d b}

structure BlockData (enc : X → Word) {L K : X → Type} [∀ x, Field (K x)]
    (c : ∀ x, L x → Word) (e : Index K) (u : ∀ x, Block (L x) (K x) d b) : Prop where
  reference : e.Item false (fun _ => True) enc (fun x => (u x).reference)
  cycles : Walks enc e (fun x => (u x).cycles)
  frame : ∃ s : ∀ x, Numbering (u x).registered, Rendered enc e s
  lines : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (l : ∀ y, L (r y)),
    Computes code (fun y => enc (r y)) → Tape code (fun y => c (r y)) l →
    LineData code (e.pull r) (fun y => (u (r y)).registered) l

variable [∀ x, Fintype (K x)] [∀ x, DecidableEq (K x)]
variable {p : X → ℕ} [∀ x, CharP (K x) (p x)] (g : e.RingOps false (fun _ => True) enc)
variable (hp : ∀ x, d < p x)

include g hp in
theorem BlockData.value (h : BlockData enc c e u) :
    e.Item false (fun _ => True) enc (fun x => Block.compute (some (u x))) := by
  obtain ⟨_,m⟩ := h.frame
  exact g.mul (g.mul h.reference (m.compute g hp)) (h.cycles.product g)

omit [∀ x, CharP (K x) (p x)] in
include g in
theorem BlockData.line {l : ∀ x, L x} (h : BlockData enc c e u) (hl : Tape enc c l) :
    e.Item false (fun _ => True) enc (fun x => Block.lines (some (u x)) (l x)) := by
  obtain ⟨_,m⟩ := h.frame
  exact (h.lines id _ (.identity _) hl).line g m.gates

variable {σ : X → Type} {D : ∀ x, σ x → Type}
variable [∀ x t, Fintype (D x t)] [∀ x t, DecidableEq (D x t)]
variable {U V : ∀ x, Sorted (D x)}
variable {F : ∀ x, Tuple (D x) (U x).sort → Option (Block (Tuple (D x) (V x).sort) (K x) d b)}

structure Blocks (enc : X → Word) (U V : ∀ x, Sorted (D x))
    {K : X → Type} [∀ x, Field (K x)] (e : Index K)
    (F : ∀ x, Tuple (D x) (U x).sort → Option (Block (Tuple (D x) (V x).sort) (K x) d b)) : Prop where
  active : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (v : ∀ y, Tuple (D (r y)) (U (r y)).sort),
    Computes code (fun y => enc (r y)) → Tape code (fun y => (U (r y)).schema.row) v →
    Tests code (fun y => (F (r y) (v y)).isSome = true)
  data : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (v : ∀ y, Tuple (D (r y)) (U (r y)).sort)
    (t : ∀ y, Block (Tuple (D (r y)) (V (r y)).sort) (K (r y)) d b),
    Computes code (fun y => enc (r y)) → Tape code (fun y => (U (r y)).schema.row) v →
    (∀ y, F (r y) (v y) = some (t y)) →
    BlockData code (fun y => (V (r y)).schema.row) (e.pull r) t

variable (h : Blocks enc U V e F)
include g h

include hp in
theorem Blocks.entries :
    Entries enc (fun x => (U x).schema) e (fun x => Block.compute ∘ F x) where
  call := by
    intro Y code r v hr hv
    apply Tape.item
    apply Tape.optional (h.active r v hr hv)
    · intro Z src a ha he
      exact (g.zero.read (r ∘ a) (hr.read a ha)).tape.cong
        (fun z => congrArg Block.compute (he z).symm)
    · intro Z src a t ha he
      have k := hr.read a ha
      have j := h.data (r ∘ a) (fun z => v (a z)) t k (hv.read _ ha) he
      exact (j.value (g.read _ k) (fun z => hp (r (a z)))).tape.cong (fun z => congrArg Block.compute (he z).symm)

omit [∀ x, CharP (K x) (p x)] in
theorem Blocks.lineEntries : Lines enc U V e (fun x => Block.lines ∘ F x) := by
  intro Y code r v w hr hv hw
  apply Tape.item
  apply Tape.optional (h.active r v hr hv)
  · intro Z src a ha he
    exact (g.zero.read (r ∘ a) (hr.read a ha)).tape.cong
      (fun z => by simp [he,Block.lines])
  · intro Z src a t ha he
    have k := hr.read a ha
    have j := h.data (r ∘ a) (fun z => v (a z)) t k (hv.read _ ha) he
    exact (j.line (g.read _ k) (hw.read _ ha)).tape.cong (fun z => congrFun (congrArg Block.lines (he z).symm) (w (a z)))

end Holant.Oracle
