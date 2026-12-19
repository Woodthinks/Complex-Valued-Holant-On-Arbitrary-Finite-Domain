import Holant.MachineData

/-! Execution of a cached program and its single final entry request. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle
open Encoding Transitions ClassicalSum Evaluating

variable {X : Type} {enc : X → Word} {S : X → Schema} {d : ℕ}
variable {K : X → Type} {e : Index K} [∀ x, Field (K x)]
variable {u : ∀ x, Row (S x).D} {a : ∀ x, Evaluating.Instruction (S x).D (K x)}
variable {v : ∀ x, Cursor (S x).D (K x)} {l : ∀ x, History (S x).D (K x)}
variable {f : ∀ x, Row (S x).D → K x}
variable (g : Catalogued enc S d) (b : e.RingOps false (fun _ => True) enc)

theorem Schema.pos_bound {K : Type} (S : Schema) {d n : ℕ} (h : S.width d) (k : K → Word)
    (hk : ∀ z, (k z).length ≤ n) (v : Cursor S.D K) :
    (S.pos k v).length ≤ fieldSize (S.span d) n + 1 := by
  cases v with
  | none => exact Nat.zero_le _
  | some z =>
    apply Nat.succ_le_succ
    rw [Tape.pair,push_length,fieldSize]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ (S.row_bound h _)) _) (hk _)

namespace Catalogued

omit [∀ x, Field (K x)] in
include g in
theorem probe (ha : Tape enc (fun x => (S x).instr (e.scalar x)) a)
    (hu : Tape enc (fun x => (S x).row) u) :
    Tape enc (fun x => (S x).pos (e.scalar x)) (fun x => (Evaluating.probe (S x).L (a x)).query (u x)) := by
  apply (g.pickData ha.records hu).mapOption
  intro Y code r v hr hv
  exact ((g.read r hr).update (hu.read _ hr) (ha.sortName.read _ hr) hv.fst).of_pair hv.snd

include g b

theorem forward (hv : Tape enc (fun x => (S x).pos (e.scalar x)) v)
    (ha : Tape enc (fun x => (S x).instr (e.scalar x)) a) :
    Tape enc (fun x => (S x).pos (e.scalar x))
      (fun x => Evaluating.step (S x).L (v x) (a x)) := by
  apply hv.bindOption
  intro Y code r w hr hw
  apply ((g.read r hr).probe (e := e.pull r) (ha.read _ hr) hw.fst).mapOption
  intro Z src t z ht hz
  have k := hr.read t ht
  exact hz.fst.of_pair (b.times (r ∘ t) k hz.snd (hw.snd.read t ht)).tape

theorem pass (hl : Tape enc (fun x => (S x).hist (e.scalar x)) l)
    (hu : Tape enc (fun x => (S x).row) u) :
    Tape enc (fun x => (S x).pos (e.scalar x))
      (fun x => (Evaluating.code (S x).L (l x)).query (u x)) := by
  let acc := fun x (s : History (S x).D (K x)) =>
    s.foldl (Evaluating.step (S x).L) (some (u x,1))
  refine (hl.prefixes acc (hu.of_pair b.one.tape).some ?_
    ((g.span.field b.clock.size).add (.const _ 1)) ?_).cong (fun x => Evaluating.pass_one _ _ _)
  · intro Y code r a l hr ha _ hv
    exact ((g.read r hr).forward (b.read r hr) hv ha).cong
      (fun y => by unfold acc; rw [List.foldl_append]; rfl)
  · exact fun x _ _ => (S x).pos_bound (g.narrow x) _ (e.scalar_size x) _

end Catalogued

namespace Entries
variable (h : Entries enc S e f)
include h b

theorem respond (hv : Tape enc (fun x => (S x).pos (e.scalar x)) v) :
    e.Item false (fun _ => True) enc (fun x => ClassicalSum.read (v x) (f x)) := by
  apply Tape.item
  apply hv.splitOption
  · intro Y code r hr he
    exact (b.zero.read r hr).tape.cong (fun y => by rw [he]; rfl)
  · intro Y code r w hr hw he
    exact (b.times r hr (h.call r _ hr hw.fst) hw.snd).tape.cong (fun y => by rw [he]; rfl)

include g in
theorem program (hl : Tape enc (fun x => (S x).hist (e.scalar x)) l) :
    Entries enc S e (fun x => (Evaluating.code (S x).L (l x)).run (f x)) where
  call := by
    intro Y code r u hr hu
    have z := b.read r hr
    exact (h.read r hr).respond z ((g.read r hr).pass z (hl.read _ hr) hu)

end Entries
end Holant.Oracle
