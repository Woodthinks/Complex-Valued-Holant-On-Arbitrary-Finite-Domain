import Holant.MachineFactor
import Holant.MachineEvaluation

/-!
# Uniform polynomial time for varying affine-quadratic factors

The compiler needs the names of a factor's variables and a procedure
for its value, with fixed bounds on alphabet size and local scope.
The operation, supports and phase groups are absent from its input.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle
open Encoding Transitions ClassicalSum Polar
variable {X : Type} {enc : X → Word} {S : X → Schema} {K : X → Type} {e : Index K}
variable {n : X → ℕ} [∀ x, Field (K x)] {d w : ℕ}

theorem Index.RingOps.product {f : ∀ x, Fin (n x) → K x}
    (b : e.RingOps false (fun _ => True) enc) (hn : Counts enc n)
    (hf : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (i : ∀ y, Fin (n (r y))),
      Computes code (fun y => enc (r y)) → Counts code (fun y => (i y).val) →
      (e.pull r).Item false (fun _ => True) code (fun y => f (r y) (i y))) :
    e.Item false (fun _ => True) enc (fun x => ∏ i, f x i) :=
  b.prod (d := Index.ordinal n) hn (hf Sigma.fst Sigma.snd (Builds.base _ _) (Unary.index _ _))

variable [∀ x i, AddCommGroup ((S x).D i)]
structure Factors (enc : X → Word) (S : X → Schema) {K : X → Type}
    (e : Index K) [∀ x, Field (K x)] [∀ x i, AddCommGroup ((S x).D i)]
    {n : X → ℕ} (t : ∀ x, Fin (n x) → Factor (S x).D (K x)) (w : ℕ) : Prop where
  count : Counts enc n
  short : ∀ x i, ((t x i).scope).length ≤ w
  scope : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (i : ∀ y, Fin (n (r y))),
    Computes code (fun y => enc (r y)) → Counts code (fun y => (i y).val) →
    Tape code (fun y => Tape.array (S (r y)).name) (fun y => (t (r y) (i y)).scope)
  value : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (i : ∀ y, Fin (n (r y))),
    Computes code (fun y => enc (r y)) → Counts code (fun y => (i y).val) →
    Entries code (fun y => S (r y)) (e.pull r) (fun y => (t (r y) (i y)).value)

namespace Factors
variable {t : ∀ x, Fin (n x) → Factor (S x).D (K x)} {z : ∀ x, Row (S x).D}
variable (b : e.RingOps false (fun _ => True) enc) (h : Factors enc S e t w)
include b h

theorem product : Entries enc S e (fun x v => ∏ i, (t x i).value v) where
  call := by
    intro Y code r v hr hv
    apply (b.read r hr).product (h.count.read r hr)
    intro Z src q i hq hi
    exact (h.value (r ∘ q) i (hr.read _ hq) hi).get (hv.read q hq)

variable [∀ x, DecidableEq (K x)] (g : Catalogued enc S d) (hz : Tape enc (fun x => (S x).row) z)
include g hz

theorem queries :
    Constraints enc S (fun x i => (t x i).constraint (S x).L (z x)) where
  count := h.count
  get := by
    intro Y code r i hr hi
    apply (g.read r hr).bounded (hz.read r hr) (h.scope r i hr hi) (fun y => h.short _ (i y))
    intro Z src q v hq hv
    exact (((h.value r i hr hi).call q v hq hv).eq (b.zero.read (r ∘ q) (hr.read _ hq))).not.decide

theorem total [∀ x, Fintype (K x)] {p : X → ℕ} [∀ x, CharP (K x) (p x)]
    (hp : ∀ x i, Fintype.card ((S x).D i) < p x) :
    e.Item false (fun _ => True) enc (fun x => ∑ v, ∏ i, (t x i).value v) := by
  let q := fun x => Constraint.joinAll (S x).L d (constraints (S x).L (z x) (t x))
  have r : Searchable enc S q := (h.queries b g hz).join (g.universal hz) g d
  exact ((h.product b).evaluate g b d (q := q) @r).cong (fun x =>
    sum_correct (S x).L (z x) (t x) (hp x) (fun i =>
      ((S x).letters_le (g.narrow x) i).trans (Nat.le_succ _)))

end Factors
end Holant.Oracle
