import Holant.MachineBlocks
import Holant.MachineRoutePanel

/-! Repeated physical line names may vary freely on the spectator coordinates.
Resetting them before the block query repeats every contributing coefficient
the same number of times. The width bound on individual letters suffices to
make this multiplicity a unit, even for an unbounded number of wires. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace Holant.Oracle
open ClassicalSum Quadratic.Mixed
open scoped Classical
attribute [local instance] tupleSort ClassicalSum.Family.tupleEq

/-- Split a row into its selected coordinates and its free spectator coordinates. -/
structure RegisteredReset (W : Type) where
  Selected : Type
  Spectator : Type
  [selectedFinite : Fintype Selected]
  [spectatorFinite : Fintype Spectator]
  split : W ≃ Selected × Spectator
  blank : Spectator

attribute [instance] RegisteredReset.selectedFinite RegisteredReset.spectatorFinite

namespace RegisteredReset

variable {W K : Type} (R : RegisteredReset W)

def canonical : R.Selected ↪ W where
  toFun i := R.split.symm (i,R.blank)
  inj' _ _ eq := congrArg Prod.fst (R.split.symm.injective eq)

def reset (w : W) : W := R.canonical (R.split w).1

theorem reset_iff (w : W) : R.reset w = w ↔ (R.split w).2 = R.blank := by
  rw [← R.split.injective.eq_iff]
  change R.split (R.split.symm ((R.split w).1,R.blank)) = R.split w ↔ _
  rw [Equiv.apply_symm_apply]
  exact ⟨fun eq => (congrArg Prod.snd eq).symm,fun eq => Prod.ext rfl eq.symm⟩

theorem reset_idempotent (w : W) : R.reset (R.reset w) = R.reset w := by
  rw [reset_iff]
  change (R.split (R.split.symm ((R.split w).1,R.blank))).2 = _
  rw [Equiv.apply_symm_apply]

variable [Fintype W] [Field K]

theorem spectator_unit (live : (Fintype.card W : K) ≠ 0) :
    (Fintype.card R.Spectator : K) ≠ 0 := by
  rw [Fintype.card_congr R.split,Fintype.card_prod,Nat.cast_mul] at live
  exact (mul_ne_zero_iff.mp live).2

theorem sum_reset (f : W → K) (fixed : ∀ w,f w ≠ 0 → R.reset w = w) :
    (∑ w,f (R.reset w)) = (Fintype.card R.Spectator : K) * ∑ w,f w := by
  have canonical_sum : (∑ i,f (R.canonical i)) = ∑ w,f w := by
    refine Fintype.sum_of_injective R.canonical R.canonical.injective _ _ ?_ (fun _ => rfl)
    intro w missing
    by_contra nz
    exact missing ⟨(R.split w).1,fixed w nz⟩
  calc
    _ = ∑ p : R.Selected × R.Spectator,f (R.canonical p.1) :=
      R.split.sum_comp (fun p => f (R.canonical p.1))
    _ = (Fintype.card R.Spectator : K) * ∑ i,f (R.canonical i) := by
      rw [Fintype.sum_prod_type,Finset.mul_sum]
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    _ = _ := by rw [canonical_sum]

theorem detects (f : W → K) (fixed : ∀ w,f w ≠ 0 → R.reset w = w)
    (live : (Fintype.card W : K) ≠ 0) :
    (∑ w,f (R.reset w)) ≠ 0 ↔ (∑ w,f w) ≠ 0 := by
  rw [R.sum_reset f fixed,mul_ne_zero_iff,and_iff_right (R.spectator_unit live)]

variable [DecidableEq K] {d b : ℕ}

omit [Fintype W] in
theorem fixed_of_encoded (B : Option (Block W K d b))
    (fixed : ∀ T,B = some T → ∀ z,R.reset (T.registered.encode z) = T.registered.encode z) :
    ∀ w,Block.lines B w ≠ 0 → R.reset w = w := by
  intro w live
  cases B with
  | none => exact (live rfl).elim
  | some T =>
    cases h : T.registered.decode w with
    | none => exact (live (by simp [Block.lines,Frame.line,h])).elim
    | some z =>
      rw [(T.registered.inverse w z).mp h]
      exact fixed T rfl z

end RegisteredReset

namespace Routing.Panel

variable {w d b p : ℕ} {K : Type} [Field K] [CharP K p] (P : Panel w)

/-- The full row cardinality is a product of nonzero small letter counts. -/
theorem wire_card_unit (base : P.row) (small : w < p) :
    (Fintype.card P.wire : K) ≠ 0 := by
  change (Fintype.card (∀ j,P.D (P.V.sort j)) : K) ≠ 0
  rw [Fintype.card_pi,Nat.cast_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  have positive : 0 < Fintype.card (P.D (P.V.sort j)) :=
    Fintype.card_pos_iff.mpr ⟨Layout.lines base j⟩
  intro zero
  exact ((P.card (P.V.sort j)).trans_lt small).not_ge
    (Nat.le_of_dvd positive ((CharP.cast_eq_zero_iff K p _).mp zero))

variable [DecidableEq K] (B : P.choice → Option (Block P.wire K d b))
  (R : P.choice → RegisteredReset P.wire)

def repeatedLines (c : P.choice) (l : P.wire) : K :=
  Block.lines (B c) ((R c).reset l)

theorem repeatedLines_detect (base : P.row) (small : w < p)
    (fixed : ∀ c l,Block.lines (B c) l ≠ 0 → (R c).reset l = l) (c : P.choice) :
    (∑ l,P.repeatedLines B R c l) ≠ 0 ↔ (∑ l,Block.lines (B c) l) ≠ 0 :=
  (R c).detects (Block.lines (B c)) (fixed c) (P.wire_card_unit base small)

end Routing.Panel

namespace Blocks
open Routing

variable {X : Type} {enc : X → Word} {w d b : ℕ} {P : X → Panel w}
  {K : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)] [∀ x,DecidableEq (K x)]
  {e : Index K} {B : ∀ x,(P x).choice → Option (Block (P x).wire (K x) d b)}

/-- The line program uses the original block query after resetting the
spectators. It performs no cardinality computation or field division. -/
theorem repeatedLines_read (ops : e.RingOps false (fun _ => True) enc)
    (blocks : Blocks enc (fun x => (P x).U) (fun x => (P x).V) e B)
    (R : ∀ x,(P x).choice → RegisteredReset (P x).wire)
    (resetRead : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (v : ∀ y,(P (r y)).choice)
      (l : ∀ y,(P (r y)).wire),Computes code (fun y => enc (r y)) →
      Tape code (fun y => (P (r y)).U.schema.row) v →
      Tape code (fun y => (P (r y)).V.schema.row) l →
      Tape code (fun y => (P (r y)).V.schema.row) (fun y => (R (r y) (v y)).reset (l y))) :
    Lines enc (fun x => (P x).U) (fun x => (P x).V) e
      (fun x => (P x).repeatedLines (B x) (R x)) := by
  intro Y code r v l hr hv hl
  exact blocks.lineEntries ops r v _ hr hv (resetRead r v l hr hv hl)

end Blocks
end Holant.Oracle
