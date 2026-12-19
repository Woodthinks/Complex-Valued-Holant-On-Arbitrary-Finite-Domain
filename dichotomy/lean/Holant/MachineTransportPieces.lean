import Holant.ResidueCenterExtension
import Holant.MachineOptions

/-! Search for matrix units in the same bounded extension used by all
transport algebras. The verifier only reads the trace projector and
tests multiplication and trace identities in the supplied coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace Holant.Oracle.Chart.Pieces
open Matrix
open scoped Classical Kronecker

variable {X I A : Type} {B : I → Type} [Fintype A] [Fintype I] [∀ i, Fintype (B i)]
  [∀ i, DecidableEq (B i)] {K : X → Type} [∀ x, Field (K x)]
  {enc : X → Word} {e : Index K} (ops : e.RingOps false (fun _ => True) enc)
  {D : ∀ x i, B i → B i → Matrix A A (K x)} {Q : ∀ x, Matrix (A × A) (A × A) (K x)}
  (m : I → ℕ)

include ops in
theorem tests (hD : ∀ i a b, MatRead enc e (fun x => D x i a b)) (hQ : MatRead enc e Q) :
    Tests enc (fun x => Pieces (D x) m ∧ normalized (D x) m = Q x) := by
  have unity : Tests enc (fun x => ∀ i (a b c d : B i),
      D x i a b * D x i c d = if b = c then D x i a d else 0) := by
    refine Known.all fun i => Known.all fun a => Known.all fun b => Known.all fun c => Known.all fun d => ?_
    by_cases h : b = c
    · simpa only [h,ite_true] using (MatRead.mul ops (hD i a b) (hD i c d)).eq (hD i a d)
    · simpa only [h,ite_false] using (MatRead.mul ops (hD i a b) (hD i c d)).eq (MatRead.zero ops A A)
  have disjoint : Tests enc (fun x => ∀ i j, i ≠ j → ∀ (a b : B i) (c d : B j),
      D x i a b * D x j c d = 0) := by
    refine Known.all fun i => Known.all fun j => ?_
    by_cases h : i = j
    · exact (Known.const enc True).iff (fun _ => by simp [h])
    · have hz : Tests enc (fun x => ∀ (a b : B i) (c d : B j), D x i a b * D x j c d = 0) :=
        Known.all fun a => Known.all fun b => Known.all fun c => Known.all fun d =>
          (MatRead.mul ops (hD i a b) (hD j c d)).eq (MatRead.zero ops A A)
      exact hz.iff (fun _ => ⟨fun u _ => u,fun u => u h⟩)
  have traceTest : Tests enc (fun x => ∀ i (a b : B i),
      (D x i a b).trace = if a = b then (m i : K x) else 0) := by
    refine Known.all fun i => Known.all fun a => Known.all fun b => ?_
    by_cases h : a = b
    · simpa only [h,ite_true] using (MatRead.trace ops (hD i a b)).eq (ops.nat (.const _ (m i)))
    · simpa only [h,ite_false] using (MatRead.trace ops (hD i a b)).eq ops.zero
  have units : Tests enc (fun x => ∀ i, (m i : K x) ≠ 0) :=
    Known.all fun i => ((ops.nat (.const _ (m i))).eq ops.zero).not
  have projector : MatRead enc e (fun x => normalized (D x) m) := by
    apply MatRead.sum ops
    intro i
    apply MatRead.smul ops _ (ops.inv (ops.nat (.const _ (m i))))
    apply MatRead.sum ops
    intro a
    apply MatRead.sum ops
    intro b
    exact MatRead.pair ops (hD i a b) (hD i b a)
  exact ((unity.and (disjoint.and (traceTest.and units))).and (projector.eq hQ)).iff
    fun _ => ⟨fun ⟨⟨a,b,c,d⟩,h⟩ => ⟨⟨a,b,c,d⟩,h⟩,
      fun ⟨⟨a,b,c,d⟩,h⟩ => ⟨⟨a,b,c,d⟩,h⟩⟩

private def input (e : Index K) : Index
    (fun x => ∀ i, B i → B i → Matrix A A (K x)) :=
  (e.columns (Tag B × A × A)).rename fun _ =>
    ⟨fun U z => U z.1.1 z.1.2.1 z.1.2.2 z.2.1 z.2.2,
      fun u i a b => Matrix.of fun r s => u (⟨i,a,b⟩,r,s),fun _ => rfl,fun _ => rfl⟩

include ops in
theorem feasible (hQ : MatRead enc e Q) :
    Tests enc (fun x => ∃ U : ∀ i, B i → B i → Matrix A A (K x),
      Pieces U m ∧ normalized U m = Q x) := by
  apply (input (B := B) (A := A) e).existsSome _ (Index.columns_clock ops.clock _)
  intro Y code a U ha hu
  have ζ := (Index.columns_item (B := Tag B × A × A) (ops.read a ha).clock
    (fun y (z : Tag B × A × A) => U y z.1.1 z.1.2.1 z.1.2.2 z.2.1 z.2.2)).mp hu
  exact tests (ops.read a ha) m (fun i b c r s => ζ (⟨i,b,c⟩,r,s)) (hQ.read a ha)

include ops in
theorem find (hQ : MatRead enc e Q)
    (hex : ∀ x, ∃ U : ∀ i, B i → B i → Matrix A A (K x), Pieces U m ∧ normalized U m = Q x) :
    ∃ U : ∀ x i, B i → B i → Matrix A A (K x), (∀ i a b, MatRead enc e (fun x => U x i a b)) ∧
      ∀ x, Pieces (U x) m ∧ normalized (U x) m = Q x := by
  let j := input (B := B) (A := A) e
  have a := j.origin (ε := false) (ok := fun _ => True) (enc := enc)
  have v := (Index.columns_item (B := Tag B × A × A) (ops.read Sigma.fst a).clock
    (fun y : (Σ x, ∀ i, B i → B i → Matrix A A (K x)) =>
      fun z => y.2 z.1.1 z.1.2.1 z.1.2.2 z.2.1 z.2.2)).mp (j.element (enc := enc))
  have ht := tests (B := B) (ops.read Sigma.fst a) m
    (fun i b c r s => v (⟨i,b,c⟩,r,s)) (hQ.read Sigma.fst a)
  obtain ⟨U,hU,h⟩ := j.witness (fun x U => Pieces U m ∧ normalized U m = Q x)
    (Index.columns_clock ops.clock _) ht hex
  have f := (Index.columns_item (B := Tag B × A × A) ops.clock
    (fun x z => U x z.1.1 z.1.2.1 z.1.2.2 z.2.1 z.2.2)).mp hU
  exact ⟨U,fun i b c r s => f (⟨i,b,c⟩,r,s),h⟩

end Holant.Oracle.Chart.Pieces
