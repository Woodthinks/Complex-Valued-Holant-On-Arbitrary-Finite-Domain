import Holant.MachinePinning
import Holant.MachineSuffix
import Holant.MachineLedger

/-!
# The accelerated pinning oracle

All calls are implemented on finite strings. On failure the row is
the one supplied by the original learning procedure, even for
certificates that do not yet cover the full solution relation.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle
open Transitions Encoding ClassicalSum Traceback

variable {X : Type} {enc : X → Word} {S : X → Schema} {d : ℕ}
variable {t : ∀ x, Row (S x).D → Bool} {c : ∀ x, Certificate (S x).D}
variable {p : ∀ x, Pins (S x).D}

theorem Tape.boot (hc : Tape enc (fun x => (S x).cert) c) :
    Tape enc (fun x => (S x).ledger) (fun x => Traceback.boot (c x)) := by
  have w : Tape enc (fun x => array (S x).tracker) (fun x => (c x).maps.map Traceback.start) :=
    hc.maps.map (fun _ _ _ hv => hv.start)
  exact hc.seed.of_pair (((nil _ (fun x => (S x).name)).of_pair w).singleton)

namespace Checkable
variable (f : Checkable enc S t) (h : Catalogued enc S d)
variable (hc : Tape enc (fun x => (S x).cert) c)
include f h hc

theorem process (hp : Tape enc (fun x => (S x).pins) p) :
    Tape enc (fun x => Tape.err (S x).row (S x).ledger) (fun x =>
      Traceback.process (S x).L.order (t x) (p x) (S x).L.keys (c x) (S x).L.indices) := by
  let n := fun x => (c x).maps.length + (S x).L.keys.length
  have q := h.indices
  have a : Counts enc n := hc.maps.count.add h.keys.count
  have b : PolyCost (fun x => (enc x).length)
      (fun x => (S x).ledgerSize d (n x) (S x).L.indices) :=
    (h.span.add (.const _ 1)).field ((q.count.size.add (.const _ 1)).array
      (q.build.length.field (a.size.array (h.trailSize a.size))))
  refine q.suffixExcept
    (fun x => Traceback.process (S x).L.order (t x) (p x) (S x).L.keys (c x))
    (hc.boot.ok _) ?_ ?_ b ?_
  · intro x i is u he
    rw [Traceback.process,he]
    rfl
  · intro Y code r i is v hr hi his hv he
    have z : Checkable code (fun y => S (r y)) (fun y => t (r y)) := f.read r hr
    have g := h.read r hr
    have w := hp.read r hr
    apply (g.pin w hi).splitOption
    · intro Z src j hj hn
      exact ((hv.read j hj).ok _).cong (fun u => by
        rw [Traceback.process,he]; simp only [Except.bind,hn])
    · intro Z src j s hj hs hn
      have v' : Checkable src (fun u => S (r (j u))) (fun u => t (r (j u))) := z.read j hj
      exact (v'.pin (g.read _ hj) (hi.read _ hj) hs (w.read _ hj) (hv.read _ hj)
        (his.read _ hj)).cong (fun u => by rw [Traceback.process,he]; simp only [Except.bind,hn])
  · intro x k _ v he
    apply (S x).ledger_bound (h.narrow x)
    have m := process_small _ _ _ _ _ _ he
    refine ⟨m.1.trans (Nat.succ_le_succ (List.drop_sublist _ _).length_le),?_⟩
    intro z hz
    exact ⟨(m.2 z hz).1.trans (List.drop_sublist _ _),(m.2 z hz).2⟩

theorem query (hp : Tape enc (fun x => (S x).pins) p) :
    Tape enc (fun x => Tape.err (S x).row (Tape.opt (S x).row)) (fun x =>
      Learning.query (S x).L.order (t x) (basic (c x)) (S x).L.keys (S x).L.indices (p x)) := by
  simp only [← query_exact]
  apply (f.process h hc hp).splitExcept
  · intro Y code r v _ hv he
    exact (hv.error _).cong (fun y => by rw [he]; rfl)
  · intro Y code r v _ hv he
    exact (hv.fst.ok _).cong (fun y => by rw [he]; rfl)

theorem accelerated {E : X → Type} {e : ∀ x, E x → Word} {tag : ∀ x, Row (S x).D → E x}
    (ht : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (v : ∀ y, Row (S (r y)).D),
      Computes code (fun y => enc (r y)) → Tape code (fun y => (S (r y)).row) v →
      Tape code (fun y => e (r y)) (fun y => tag (r y) (v y))) :
    Callable enc S e (fun x => Learning.accelerated (S x).L (t x) (tag x) (basic (c x))) where
  test := @f
  ask := by
    intro Y code r p hr hp
    have z : Checkable code (fun y => S (r y)) (fun y => t (r y)) := f.read r hr
    exact (z.query (h.read r hr) (hc.read _ hr) hp).mapError
      (fun q _ hq hv => ht (r ∘ q) _ (hr.read q hq) hv)

end Checkable
end Holant.Oracle
