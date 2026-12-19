import Holant.MachinePrepared
import Holant.MachineTrial
import Holant.MachineGrow
import Holant.MachineBatch

/-! Polynomial time preparation of a transition certificate from the
current list of samples. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle
open Encoding Transitions ClassicalSum

variable {X : Type} {enc : X → Word} {S : X → Schema} {d : ℕ}
variable {E : X → Type} {e : ∀ x, E x → Word}
variable {Q : ∀ x, Learning.Oracle (E x) (S x).D}
variable {l : ∀ x, List (Row (S x).D)} {s : ∀ x, Row (S x).D} {k : ∀ x, Key (S x).D}

variable (h : Callable enc S e Q) (g : Catalogued enc S d)
variable {lower : Learning.Solver} (hl : Programmable lower)
variable (hx : Tape enc (fun x => Tape.array (S x).row) l)
include h g hl hx

theorem Callable.one (hs : Tape enc (fun x => (S x).row) s)
    (hk : Tape enc (fun x => (S x).key) k) :
    Tape enc (fun x => Tape.err (e x) (Tape.opt (S x).table))
      (fun x => Traceback.one lower (S x).L (Q x) (l x) (s x) (k x)) := by
  unfold Traceback.one
  apply (h.fork g (g.before hk.index) hk.index hk.source hk.target).bind
  intro Y code r t hr ht
  apply ht.splitOption
  · intro Z src q _ he
    exact ((Tape.none _ _).ok _).cong (fun y => by simp [he])
  · intro Z src q w hq hw he
    have f := hr.read q hq
    have b := h.read (r ∘ q) f
    have z := g.read (r ∘ q) f
    have i := hk.read (r ∘ q) f
    simp only [he]
    apply (b.grow z i.index i.source i.target hw).bind
    intro W inp u v hu hv
    have j := i.read u hu
    have ft := f.read u hu
    have y := hx.read (r ∘ q ∘ u) ft
    exact (b.read u hu).learn (z.read u hu) hv j.index y.count
      ((hs.read _ ft).sample y) hl j.source j.target

theorem Callable.prepared :
    Tape enc (fun x => Tape.err (e x) (S x).cert)
      (fun x => Traceback.prepared lower (S x).L (Q x) (l x)) := by
  unfold Traceback.prepared
  apply (h.ask id _ (.identity _) g.emptyPins).bind
  intro Y code r t hr ht
  apply ht.splitOption
  · intro Z src q _ he
    simp only [he]
    apply Tape.ok
    exact (Tape.none _ _).build.field (Tape.nil _ _).build
  · intro Z src q w hq hw he
    have f := hr.read q hq
    have z := g.read (r ∘ q) f
    have u : Tape src (fun y => Tape.err (e (r (q y))) (Tape.array (Tape.opt (S (r (q y))).table)))
        (fun y => Learning.batch
          (Traceback.one lower (S (r (q y))).L (Q (r (q y))) (l (r (q y))) (w y))
          (S (r (q y))).L.keys) := by
      apply z.keys.batch
      intro W inp a v ha hv
      have j := f.read a ha
      exact (h.read (r ∘ q ∘ a) j).one (z.read _ ha) hl (hx.read _ j) (hw.read _ ha) hv
    simp only [he]
    apply u.bind
    intro W inp a v ha hv
    apply Tape.ok
    exact (hw.some.read _ ha).build.field
      (hv.filterMap (f := fun _ => id) (fun _ _ _ h' => h')).build

end Holant.Oracle
