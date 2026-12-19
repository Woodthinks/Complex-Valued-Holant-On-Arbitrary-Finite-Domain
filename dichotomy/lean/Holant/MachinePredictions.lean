import Holant.MachineThin
import Holant.MachinePass

/-! Size and access for tentative maps, including the failure backstop. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle
open Transitions Encoding ClassicalSum Traceback

namespace Schema
variable (S : Schema)

def trailSize (d m : ℕ) := fieldSize (S.entries.span d)
  (recordsSize (Fintype.card S.I) (fieldSize (S.entries.span d) m))

theorem trail_bound {d m : ℕ} (h : S.width d) {g : Trail S.D}
    (hm : Thin (Fintype.card S.I) m g) :
    (S.tracker g).length ≤ S.trailSize d m := by
  have a : S.entries.width d := fun p => h p.1
  rw [tracker,push_length,trailSize,fieldSize]
  apply Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ (S.entries.row_bound a _)) _)
  apply Tape.array_bound _ _ hm.1
  intro z hz
  rw [Tape.pair,push_length,fieldSize,unary,List.length_replicate]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ (S.entries.row_bound a _)) _)
    (hm.2 _ hz).le

abbrev ledger := Tape.pair (Tape.opt S.row) S.bank

end Schema

variable {X Y : Type} {enc : X → Word} {code : Y → Word} {S : X → Schema} {d : ℕ}
variable {t : ∀ x, Row (S x).D → Bool} {p : ∀ x, Pins (S x).D}
variable {v : ∀ x, State (S x).D} {c : ∀ x, Learning.Proposals (S x).D}

theorem Catalogued.trailSize (h : Catalogued enc S d) {m : X → ℕ}
    (hm : PolyCost (fun x => (enc x).length) m) :
    PolyCost (fun x => (enc x).length) (fun x => (S x).trailSize d (m x)) :=
  h.entries.span.field (h.card.size.array (h.entries.span.field hm))

structure Predictions (enc : X → Word) (S : X → Schema)
    (c : ∀ x, Learning.Proposals (S x).D) : Prop where
  seed : Tape enc (fun x => Tape.opt (S x).row) (fun x => (c x).seed)
  tables : Tape enc (fun x => Tape.array (S x).table)
    (fun x => (c x).devices.map Learning.Device.table)
  blame : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (u : ∀ y, Cursor (S (r y)).D),
    Computes code (fun y => enc (r y)) → Tape code (fun y => (S (r y)).cursor) u →
    Tape code (fun y => (S (r y)).row) (fun y => Traceback.locate (c (r y)).devices (u y))

theorem Predictions.read (h : Predictions enc S c) (r : Y → X)
    (hr : Computes code (fun y => enc (r y))) :
    Predictions code (fun y => S (r y)) (fun y => c (r y)) where
  seed := h.seed.read r hr
  tables := h.tables.read r hr
  blame s _ hs := h.blame (r ∘ s) _ (hr.read s hs)

theorem Predictions.count (h : Predictions enc S c) :
    Counts enc (fun x => (c x).devices.length) :=
  h.tables.count.cong (fun _ => List.length_map ..)

theorem Checkable.predictions (f : Checkable enc S t) (h : Catalogued enc S d)
    (hp : Tape enc (fun x => (S x).pins) p)
    (hv : Tape enc (fun x => (S x).ledger) v) :
    Predictions enc S (fun x => snapshot (t x) (p x) (v x)) where
  seed := hv.fst
  tables := hv.snd.tables.cong (fun _ => Traceback.tables_eq _ _ _)
  blame := by
    intro Y code r u hr hu
    have a : Checkable code (fun y => S (r y)) (fun y => t (r y)) := f.read r hr
    exact a.traceback (h.read r hr) (hp.read _ hr) (hv.snd.read _ hr) hu

end Holant.Oracle
