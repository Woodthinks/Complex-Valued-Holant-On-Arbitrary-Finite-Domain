import Holant.MachinePairs
import Holant.MachinePadded

/-! Compiling a variable collection of differently sized pure wires.
Only valid pairs of spin indices are passed to the entry query. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Tour

variable {X : Type} {enc : X → Word} {K : X → Type} {e : Index K}
variable {n d : X → ℕ} {P : ∀ x, Pairing (n x)}
variable {w : ∀ x, Fin (n x) → ℕ} {A : ∀ x, End (n x) → ℕ → ℕ → K x}

structure LocalPairs (enc : X → Word) {K : X → Type} (e : Index K) {n : X → ℕ}
    (P : ∀ x, Pairing (n x)) (w : ∀ x, Fin (n x) → ℕ) (A : ∀ x, End (n x) → ℕ → ℕ → K x) :
    Prop extends PairProgram enc P where
  spins : ∀ {Y : Type} {src : Y → Word} (r : Y → X) (i : ∀ y, Fin (n (r y))),
    Computes src (fun y => enc (r y)) → Counts src (fun y => (i y).val) →
    Counts src (fun y => w (r y) (i y))
  entry : ∀ {Y : Type} {src : Y → Word} (r : Y → X) (s : ∀ y, End (n (r y)))
    (u v : Y → ℕ), Computes src (fun y => enc (r y)) →
    Counts src (fun y => (s y).1.val) → Tests src (fun y => (s y).2) →
    Counts src u → Counts src v →
    (∀ y, u y < w (r y) (s y).1) → (∀ y, v y < w (r y) ((P (r y)).join (s y)).1) →
    (e.pull r).Item false (fun _ => True) src (fun y => A (r y) (s y) (u y) (v y))

namespace LocalPairs
variable [∀ x, Field (K x)] (h : LocalPairs enc e P w A)
variable (k : e.RingOps false (fun _ => True) enc) (hd : Counts enc d)
include h k hd

theorem pad : Pairs enc e P (fun x => (P x).pad (w x) (A x) (d x)) where
  toPairProgram := h.toPairProgram
  dimension := hd
  entry := by
    intro Y src r s u v hr hi hb hu hv
    have a := h.spins r (fun y => (s y).1) hr hi
    have b := h.spins r (fun y => ((P (r y)).join (s y)).1) hr (h.mate r s hr hi hb).1
    apply Tape.item
    apply Tape.cases _ ((hu.lt a).and (hv.lt b))
    · let T := {y // (u y).val < w (r y) (s y).1 ∧ (v y).val < w (r y) ((P (r y)).join (s y)).1}
      let q := fun y : T => y.val
      have m := h.entry (r ∘ q) (fun y => s (q y)) (fun y => (u (q y)).val)
        (fun y => (v (q y)).val) (hr.pullback q) (hi.pullback q) (hb.read q (.identity _))
        (hu.pullback q) (hv.pullback q) (fun y => y.property.1) (fun y => y.property.2)
      exact m.tape.cong (fun y => (ite_eq_left y.property).symm)
    · exact ((k.zero.read r hr).tape.read Subtype.val (.identity _)).cong
        (fun y => (ite_eq_right y.property).symm)

theorem solve (hw : ∀ x i, w x i ≤ d x)
    (q : ∀ x, End (n x) → Prop) [∀ x, DecidablePred (q x)]
    (ha : ∀ x s i j, A x ((P x).join s) i j = A x s j i)
    (hq : ∀ x s, q x ((P x).join s) ↔ ¬q x s) :
    e.Item false (fun _ => True) enc (fun x => (P x).small (w x) (A x) (q x)) :=
  ((h.pad k hd).walks.product k).cong (fun x =>
    ((P x).small_eval (w x) (A x) (q x) (hq x) (hw x) (ha x)).symm)

end LocalPairs
end Holant.Oracle.Tour
