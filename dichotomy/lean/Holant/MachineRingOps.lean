import Holant.MachineAccumulator

/-! Uniformly computable finite-ring operations.

The carrier, its cardinality and the operation tables vary with the
instance. Each result is an index in the same carrier. This invariant
keeps long products and repeated powers within the original clock.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Index

variable {X Y : Type} {A B : X → Type} {ε : Bool} {ok : Answer → Prop}
variable {enc : X → Word} {code : Y → Word} {e : Index A}

structure RingOps (e : Index A) [∀ x, CommRing (A x)]
    (ε : Bool) (ok : Answer → Prop) (enc : X → Word) : Prop where
  clock : e.Clock ε ok enc
  zero : e.Item ε ok enc (fun _ => 0)
  one : e.Item ε ok enc (fun _ => 1)
  plus : ∀ {Y : Type} {code : Y → Word} (a : Y → X) {v w : ∀ y, A (a y)},
    Builds ε ok code (fun y => enc (a y)) →
    (e.pull a).Item ε ok code v → (e.pull a).Item ε ok code w →
    (e.pull a).Item ε ok code (fun y => v y + w y)
  times : ∀ {Y : Type} {code : Y → Word} (a : Y → X) {v w : ∀ y, A (a y)},
    Builds ε ok code (fun y => enc (a y)) →
    (e.pull a).Item ε ok code v → (e.pull a).Item ε ok code w →
    (e.pull a).Item ε ok code (fun y => v y * w y)

namespace RingOps

section Ring
variable [∀ x, CommRing (A x)] (r : e.RingOps ε ok enc)
variable {v w : ∀ x, A x}
include r

theorem read (a : Y → X) (ha : Builds ε ok code (fun y => enc (a y))) :
    (e.pull a).RingOps ε ok code where
  clock := r.clock.read a ha
  zero := r.zero.read a ha
  one := r.one.read a ha
  plus b v w h := r.plus (a ∘ b) (v := v) (w := w) (ha.read b h)
  times b v w h := r.times (a ∘ b) (v := v) (w := w) (ha.read b h)

theorem add (h : e.Item ε ok enc v) (g : e.Item ε ok enc w) :
    e.Item ε ok enc (fun x => v x + w x) :=
  r.plus id (Builds.identity _) h g

theorem mul (h : e.Item ε ok enc v) (g : e.Item ε ok enc w) :
    e.Item ε ok enc (fun x => v x * w x) :=
  r.times id (Builds.identity _) h g

theorem neg (h : e.Item ε ok enc v) : e.Item ε ok enc (fun x => -v x) := by
  apply e.determine r.clock
  have t := r.plus Sigma.fst e.origin e.element (h.read _ e.origin)
  exact (t.eq (r.zero.read _ e.origin)).iff (fun _ => eq_neg_iff_add_eq_zero.symm)

theorem sub (h : e.Item ε ok enc v) (g : e.Item ε ok enc w) :
    e.Item ε ok enc (fun x => v x - w x) :=
  (r.add h (r.neg g)).cong (fun _ => (sub_eq_add_neg _ _).symm)

theorem pow (h : e.Item ε ok enc v) {n : X → ℕ} (hn : Unary ε ok enc n) :
    e.Item ε ok enc (fun x => v x ^ n x) := by
  refine e.scan (fun x i => v x ^ i) r.clock hn (r.one.cong (fun _ => (pow_zero _).symm)) ?_
  intro Y code a k _ ha _ hv
  exact (r.times a ha hv (h.read _ ha)).cong (fun _ => (pow_succ _ _).symm)

theorem nat {n : X → ℕ} (hn : Unary ε ok enc n) :
    e.Item ε ok enc (fun x => (n x : A x)) := by
  refine e.scan (fun x i => (i : A x)) r.clock hn
    (r.zero.cong (fun _ => Nat.cast_zero.symm)) ?_
  intro Y code a k _ ha _ hv
  exact (r.plus a ha hv (r.one.read _ ha)).cong (fun _ => (Nat.cast_succ _).symm)

end Ring

section Field
variable [∀ x, Field (A x)] (r : e.RingOps ε ok enc)
variable {v w : ∀ x, A x}
include r

theorem inv (h : e.Item ε ok enc v) : e.Item ε ok enc (fun x => (v x)⁻¹) := by
  apply e.determine r.clock
  have a := h.read Sigma.fst e.origin
  have b := r.zero.read Sigma.fst e.origin
  have c := e.element (ε := ε) (ok := ok) (enc := enc)
  have u := (r.times Sigma.fst e.origin c a).eq (r.one.read _ e.origin)
  apply (((a.eq b).and (c.eq b)).or u).iff
  intro y
  by_cases hy : v y.1 = 0
  · simp [hy]
  · simp [hy,← one_div,eq_div_iff hy]

theorem div (h : e.Item ε ok enc v) (g : e.Item ε ok enc w) :
    e.Item ε ok enc (fun x => v x / w x) :=
  (r.mul h (r.inv g)).cong (fun _ => (div_eq_mul_inv _ _).symm)

end Field
end RingOps
end Holant.Oracle.Index
