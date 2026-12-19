import Holant.MachineTransitionSource
import Holant.MachineRouteNativeTerminal

/-! The numerical test on an existing transfer key only reads the
regrouped partial trace. The exponent used by the physical certificate
does not enter the machine. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

namespace Holant.Oracle.Transfer

open ClassicalSum.Cycle Routing

variable {X : Type} {enc : X → Word} {K : X → Type} [∀ x, Field (K x)]
  [∀ x,DecidableEq (K x)] {e : Index K} {b d w : ℕ}

def terminalRegrouped {k : Type} [Field k] [DecidableEq k]
    (π : Equiv.Perm (Fin d × Fin d)) (u : Key b d k) : Bool :=
  decide (u.1 = u.2.1 ∧ partialTrace (u.2.2.submatrix π π) ≠ 0)

theorem terminalRegrouped_read (g : e.RingOps false (fun _ => True) enc)
    (π : Equiv.Perm (Fin d × Fin d)) {u : ∀ x,Key b d (K x)} (h : Keys enc e u) :
    Tests enc (fun x => terminalRegrouped π (u x)) := by
  let z (x : X) := partialTrace ((u x).2.2.submatrix π π)
  have read (i j : Fin d) : e.Item false (fun _ => True) enc (fun x => z x i j) := by
    change e.Item false (fun _ => True) enc (fun x =>
      ∑ k : Fin d, (u x).2.2 (π (k,i)) (π (k,j)))
    apply g.sum_fixed
    intro k
    exact enterBox (M := fun x => (u x).2.2) (i := fun _ => (π (k,i)).1) (j := fun _ => (π (k,i)).2)
      (k := fun _ => (π (k,j)).1) (l := fun _ => (π (k,j)).2) h.snd.snd
      (.const _ _) (.const _ _) (.const _ _) (.const _ _)
  have entries : Tests enc (fun x => ∀ i : Fin d × Fin d, z x i.1 i.2 = 0) :=
    Known.all (fun i => (read i.1 i.2).tape.eq g.zero.tape e.scalar_unique)
  have nz : Tests enc (fun x => z x ≠ 0) := entries.not.iff (fun x => by
    exact not_congr ⟨fun q => Matrix.ext (fun i j => q (i,j)),
      fun q i => congrFun (congrFun q i.1) i.2⟩)
  exact ((h.fst.eq h.snd.fst (fun _ => Tape.number_unique)).and nz).decide

variable {U : X → Type} {a : ∀ x,U x → Word} {S : ∀ x,Schedule (U x) b d (K x)}

theorem Source.compile_regrouped (h : Source enc a e S) (g : e.RingOps false (fun _ => True) enc)
    (π : Equiv.Perm (Fin d × Fin d)) (r : ∀ x i, ((S x).run.names i).length ≤ w) :
    Access enc a (fun x => (S x).withTerminal (terminalRegrouped π)) w := by
  apply Schedule.access_with_terminal (name := fun x => keyCode (e.scalar x))
  · refine ⟨⟨fun x => key_inj (e.scalar_unique x),r,keyBound g,h.steps,h.initial,?_⟩,h.enter,?_,?_⟩
    · intro Y code f i v hf hi hv
      exact options_read (b := b) (d := d) (u := v) (l := fun j => (S (f j)).options (i j))
        (g.read f hf) hv (h.options f i hf hi)
    · intro Y code f i y v hf hi hy hv
      exact action_read (b := b) (d := d) (u := v) (l := fun j => (S (f j)).action (i j) (y j))
        (g.read f hf) hv (h.action f i y hf hi hy)
    · intro Y code f v hf hv
      exact terminal_read (b := b) (d := d) (u := v) (g.read f hf) hv
  · intro Y code f v hf hv
    exact terminalRegrouped_read (g.read f hf) π hv

end Holant.Oracle.Transfer
