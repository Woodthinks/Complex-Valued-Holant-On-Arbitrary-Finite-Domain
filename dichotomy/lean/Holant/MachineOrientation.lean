import Holant.MachineOriented
import Holant.MachineLeast

/-! The bit programs for orienting the pure cycles. The only
graph-specific call is the mate of one end of a wire. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Tour
open Orbit

variable {X Y : Type} {enc : X → Word} {src : Y → Word} {n : X → ℕ}

structure PairProgram (enc : X → Word) {n : X → ℕ} (P : ∀ x, Pairing (n x)) : Prop where
  length : Counts enc n
  mate : ∀ {Y : Type} {src : Y → Word} (r : Y → X) (s : ∀ y, End (n (r y))),
    Computes src (fun y => enc (r y)) → Counts src (fun y => (s y).1.val) →
    Tests src (fun y => (s y).2) →
    Counts src (fun y => ((P (r y)).join (s y)).1.val) ∧
    Tests src (fun y => ((P (r y)).join (s y)).2)

namespace PairProgram
open Pairing
variable {P : ∀ x, Pairing (n x)} (h : PairProgram enc P)

theorem rank {s : ∀ x, End (n x)} (hi : Counts enc (fun x => (s x).1.val))
    (hb : Tests enc (fun x => (s x).2)) :
    Counts enc (fun x => (code (s x)).val) :=
  (hb.number (fun b => (Diagram.loopNo b).val)).add ((Unary.const _ 2).mul hi)

include h
theorem read (r : Y → X) (hr : Computes src (fun y => enc (r y))) :
    PairProgram src (fun y => P (r y)) where
  length := h.length.read _ hr
  mate q s hq := h.mate (r ∘ q) s (hr.read _ hq)

theorem circuit : Indexed enc (fun x => (P x).circuit) where
  length := h.length.mul (.const _ 2)
  next := by
    let m := fun x => n x * 2
    let s := fun y : Range m => code.symm y.2
    have j := Unary.index (ε := false) (ok := fun _ => True) enc m
    have hi : Counts (atIndex enc m) (fun y => (s y).1.val) := j.div (.const _ 2)
    have q : Counts (atIndex enc m) (fun y =>
        (finProdFinEquiv.symm (show Fin (n y.1*2) from y.2)).2.val) := j.mod (.const _ 2)
    have hb : Tests (atIndex enc m) (fun y => (s y).2) := (Unary.asFin q).map Diagram.loopNo.symm
    obtain ⟨a,b⟩ := h.mate Sigma.fst s (Builds.base enc m) hi hb
    exact rank (s := fun y => (P y.1).advance (s y)) a (b.map Bool.not)

theorem source {s : ∀ x, End (n x)} (hi : Counts enc (fun x => (s x).1.val))
    (hb : Tests enc (fun x => (s x).2)) :
    Counts enc (fun x => ((P x).root (s x)).val) :=
  h.circuit.minimum (i := fun x => code (s x)) (rank (s := s) hi hb)

theorem choose {i : ∀ x, Fin (n x)} (hi : Counts enc (fun x => (i x).val)) :
    Tests enc (fun x => ((P x).lead (i x)).2) := by
  have a := h.source (s := fun x => (i x,false)) hi (.const _ false)
  have b := h.source (s := fun x => (i x,true)) hi (.const _ true)
  apply ((a.lt b).not.decide).cong
  intro x
  unfold lead
  split
  · next t => exact decide_eq_false (not_not.mpr t)
  · next t => exact decide_eq_true t

omit h in
theorem apply_map {m : ℕ} (q : Pairing m) (i : Fin m) : (q.join (q.lead i)).1.val = (q.cycleMap i).val := rfl

theorem neighbor {i : ∀ x, Fin (n x)} (t : Counts enc (fun x => (i x).val)) :
    Counts enc (fun x => ((P x).cycleMap (i x)).val) := by
  let v := fun x => (P x).lead (i x)
  have u : Counts enc (fun x => (v x).1.val) :=
    t.cong (fun x => (congrArg Fin.val ((P x).lead_fst (i x))).symm)
  have a : Tests enc (fun x => (v x).2) := h.choose (i := i) t
  have g := h.mate id v (Builds.identity enc) u a
  exact g.1.cong (fun x => apply_map (P x) (i x))

theorem along : Indexed enc (fun x => (P x).cycleMap) where
  length := h.length
  next := (h.read Sigma.fst (Builds.base enc n)).neighbor (i := fun y => y.2) (Unary.index enc n)

end PairProgram
end Holant.Oracle.Tour
