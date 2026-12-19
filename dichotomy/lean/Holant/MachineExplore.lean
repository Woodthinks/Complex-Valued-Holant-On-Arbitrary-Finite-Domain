import Holant.MachinePredictions
import Holant.MachineUntil

/-! A polynomially bounded sweep with one pass over the history on failure. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle
open Transitions Encoding ClassicalSum Traceback

namespace Traceback
variable {ι C : Type} {D : ι → Type}
variable [Fintype ι] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
variable [DecidableEq C] (o : OrderOf ι) (u : Row D) (r : ℕ) (color : Row D → C)
variable (test : Row D → Bool) (c : Learning.Proposals D)

theorem halt {x : Row D} {k : ℕ} (h : explore o u r color test c k = .error x) :
    explore o u r color test c (k+1) = .error x := by
  rw [explore,h]
  by_cases m : r ≤ k
  · simp [m,Except.bind]
  cases k with
  | zero => contradiction
  | succ j => rw [explore] at h; simp [show ¬r ≤ j by omega] at h

def examine (ts : List (Trail D)) : Except (Row D) (List (Trail D)) :=
  match ts.find? (fun f => !(test (act f.table u))) with
  | some f => .error ((reveal test c.devices f).blame u)
  | none => .ok (retain (fun f => color (act f.table u)) ts)

end Traceback

namespace Predictions
variable {X : Type} {enc : X → Word} {S : X → Schema} {d : ℕ}
variable {t : ∀ x, Row (S x).D → Bool} {c : ∀ x, Learning.Proposals (S x).D}
variable {u : ∀ x, Row (S x).D} {r : X → ℕ} {l i : ∀ x, (S x).I}
variable (a : Predictions enc S c) (h : Catalogued enc S d) (f : Checkable enc S t)
variable (hu : Tape enc (fun x => (S x).row) u)
variable (hl : Tape enc (fun x => (S x).name) l) (hi : Tape enc (fun x => (S x).name) i)
include a h f hu hl hi

theorem examine {ts : ∀ x, List (Trail (S x).D)}
    (ht : Tape enc (fun x => Tape.array (S x).tracker) ts) :
    Tape enc (fun x => Tape.err (S x).row (Tape.array (S x).tracker)) (fun x =>
      Traceback.examine (u x) (pairColor (l x) (i x)) (t x) (c x) (ts x)) := by
  have m := ht.find (p := fun x g => !(t x (act g.table (u x))))
    (fun q _ hq hg => (f q _ hq ((h.read q hq).act hg.track (hu.read _ hq))).map Bool.not)
  apply m.splitOption
  · intro Y code q hq he
    simp only [Traceback.examine,he]
    apply Tape.ok
    apply (ht.read q hq).retainBy
    intro Z src w g j hw hg hj
    have v := hq.read w hw
    have k := h.read (q ∘ w) v
    have y := hu.read (q ∘ w) v
    exact k.pairMatch (k.act hg.track y) (k.act hj.track y) (hl.read _ v) (hi.read _ v)
  · intro Y code q g hq hg he
    simp only [Traceback.examine,he]
    have z : Checkable code (fun y => S (q y)) (fun y => t (q y)) := f.read q hq
    exact (a.blame q _ hq (z.jump (h.read q hq) hg (hu.read _ hq))).error _

theorem explore (hr : Counts enc r) :
    Tape enc (fun x => Tape.err (S x).row (Tape.array (S x).tracker)) (fun x =>
      Traceback.explore (S x).L.order (u x) (r x) (pairColor (l x) (i x))
        (t x) (c x) (Fintype.card (S x).I)) := by
  let w := fun x => Traceback.explore (S x).L.order (u x) (r x)
    (pairColor (l x) (i x)) (t x) (c x)
  refine Tape.scanExcept w h.card (h.identity.start.singleton.ok _)
    (fun _ _ _ _ => Traceback.halt _ _ _ _ _ _)
    ?_ ((PolyCost.const _ (d*d)).array (h.trailSize a.count.size)) ?_
  · intro Y code q k gs _ hq hk hv he
    have z : Checkable code (fun y => S (q y)) (fun y => t (q y)) := f.read q hq
    have b := a.read q hq
    have j := h.read q hq
    have exp := j.expandTrail b.tables hk hv
    have v := b.examine (t := fun y => t (q y)) j @z (hu.read _ hq) (hl.read _ hq) (hi.read _ hq) exp
    apply (Tape.choose ((hr.read q hq).le hk) v (j.identity.start.singleton.ok _)).cong
    intro y
    unfold w at he ⊢
    rw [Traceback.explore,he]
    rfl
  · intro x k hk gs he
    apply Tape.array_bound
    · apply (explore_width _ _ _ _ _ _ he).trans
      rw [Fintype.card_prod]
      exact Nat.mul_le_mul ((S x).letters_le (h.narrow x) _) ((S x).letters_le (h.narrow x) _)
    · intro g hg
      exact (S x).trail_bound (h.narrow x)
        (((explore_good _ _ _ _ _ _ he).2 g hg).mono hk le_rfl)

theorem pick (hr : Counts enc r) {s : ∀ x, (S x).D (l x)} {v : ∀ x, (S x).D (i x)}
    (hs : Tape enc (fun x => (S x).letter (l x)) s)
    (hv : Tape enc (fun x => (S x).letter (i x)) v) :
    Tape enc (fun x => Tape.err (S x).row (Tape.opt (S x).tracker)) (fun x =>
      Traceback.pick (S x).L.order (t x) (c x) (u x) (r x) (l x) (i x) (s x) (v x)) := by
  unfold Traceback.pick
  apply (a.explore h f hu hl hi hr).bind
  intro Y code q gs hq hg
  apply Tape.ok
  apply hg.find
  intro Z src w g hw ht
  have m := hq.read w hw
  have b := h.read (q ∘ w) m
  exact (b.pairCheck (b.act ht.track (hu.read _ m)) (hl.read _ m)
    (hi.read _ m) (hs.read _ m) (hv.read _ m)).decide

end Predictions
end Holant.Oracle
