import Holant.MachineStage
import Holant.MachineGates
import Holant.MachineAccelerate

/-!
# Compiling the pipeline

A sample query reads a unary stage number, with all stored samples
accessible from the caller. Each stage writes one certificate.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle
open Encoding Transitions ClassicalSum Stage

namespace Schema
variable {E : Type} (S : Schema) (e : E → Word)

def message : Learning.Message E S.D → Word
  | .inl u => false :: e u
  | .inr z => true :: Tape.pair unary S.row z

end Schema

variable {X Y : Type} {enc : X → Word} {code : Y → Word} {S : X → Schema} {d : ℕ}
variable {E : X → Type} {e : ∀ x, E x → Word} {Q : ∀ x, Learning.Oracle (E x) (S x).D}
variable {gs : ∀ x, List (Learning.Gate (S x).D)} {s : ∀ x, Learning.Samples (S x).D}

def SampleAccess (enc : X → Word) (S : X → Schema) (s : ∀ x, Learning.Samples (S x).D) : Prop :=
  ∀ {Y : Type} {code : Y → Word} (r : Y → X) (k : Y → ℕ),
    Computes code (fun y => enc (r y)) → Counts code k →
    Tape code (fun y => Tape.array (S (r y)).row) (fun y => s (r y) (k y))

theorem SampleAccess.read (f : SampleAccess enc S s) (r : Y → X)
    (hr : Computes code (fun y => enc (r y))) :
    SampleAccess code (fun y => S (r y)) (fun y => s (r y)) :=
  fun q k hq => f (r ∘ q) k (hr.read _ hq)

namespace Callable
variable (a : Callable enc S e Q) (g : GateList enc S gs) (h : Catalogued enc S d)
variable {k : X → ℕ} {c : ∀ x, Certificate (S x).D}

include a in
theorem initial : Callable enc S (fun x => (S x).message (e x))
    (fun x => Learning.initial (Q x)) where
  test := a.test
  ask := by
    intro Y code r p hr hp
    apply (a.ask r _ hr hp).mapError
    intro Z src q v _ hv
    exact (Builds.const _ [false]).append hv.build

include a g in
theorem running (hk : Counts enc k) : Checkable enc S (fun x => runningTest (Q x) (gs x) (k x)) :=
  fun r v hr hv => (a.test r v hr hv).map₂ (g.test id _ (.identity _) hk r v hr hv) Bool.and

include a g h

theorem decoded (hk : Counts enc k) (hc : Tape enc (fun x => (S x).cert) c) :
    Callable enc S (fun x => (S x).message (e x))
      (fun x => Stage.decoded (S x).L (Q x) (gs x) (k x) (c x)) := by
  have t : Checkable enc S (fun x => runningTest (Q x) (gs x) (k x)) := a.running g hk
  have z : Callable enc S (fun x => (S x).message (e x)) (fun x =>
      Learning.accelerated (S x).L (runningTest (Q x) (gs x) (k x))
        (fun v => Sum.inr (k x-1,v)) (Traceback.basic (c x))) := by
    apply t.accelerated h hc
    intro Y code r v hr hv
    exact (Builds.const _ [true]).append (((hk.sub (.const _ 1)).read r hr).field hv.build)
  constructor
  · intro Y code r v hr hv
    simp only [Stage.decoded_test]
    exact t r v hr hv
  · intro Y code r p hr hp
    apply (Tape.choose (hk.zero.read r hr) (a.initial.ask r p hr hp) (z.ask r p hr hp)).cong
    intro y
    unfold Stage.decoded
    split <;> rfl

variable {lower : Learning.Solver} (hl : Programmable lower) (hs : SampleAccess enc S s)
include hl hs

theorem advance :
    Tape enc (fun x => Tape.err ((S x).message (e x)) (S x).cert)
      (fun x => Stage.advance lower (S x).L (Q x) (gs x) (s x) (gs x).length) := by
  let w := fun x => Stage.advance lower (S x).L (Q x) (gs x) (s x)
  refine Tape.scanExcept w g.count ?_ ?_ ?_ (h.certSize h.keys.count.size) ?_
  · change Tape enc _ (fun x => (Except.ok ⟨none,[]⟩ :
      Except (Learning.Message (E x) (S x).D) (Certificate (S x).D)))
    apply Tape.ok
    exact (Tape.none _ _).build.field (Tape.nil _ _).build
  · intro x k _ u he
    unfold w at he ⊢
    rw [Stage.advance,he]
    rfl
  · intro Y code r k v lt hr hk hv he
    have z := h.read r hr
    have q := (a.read r hr).decoded (g.read r hr) z hk hv
    have b := (g.get r k lt hr hk).attach q z
    apply (b.prepared z hl (hs r k hr hk)).cong
    intro y
    unfold w at he ⊢
    rw [Stage.advance,he]
    simp only [Except.bind,lt y,↓reduceDIte]
  · exact fun x _ _ _ he => (S x).cert_bound (h.narrow x) _ (Stage.advance_size _ _ _ _ _ he)

theorem attempt {p : ∀ x, Pins (S x).D} (hp : Tape enc (fun x => (S x).pins) p) :
    Tape enc (fun x => Tape.err ((S x).message (e x)) (Tape.opt (S x).row))
      (fun x => Learning.attempt lower (S x).L (Q x) (gs x) (s x) (p x)) := by
  simp only [← Stage.attempt_exact]
  apply (a.advance g h hl hs).bind
  intro Y code r c hr hc
  have z := g.read r hr
  exact ((a.read r hr).decoded z (h.read _ hr) z.count hc).ask id _ (.identity _) (hp.read _ hr)

end Callable
end Holant.Oracle
