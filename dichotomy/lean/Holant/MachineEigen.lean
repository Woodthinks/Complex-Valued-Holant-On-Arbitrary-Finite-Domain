import Holant.MachineRendered

/-!
# Extracting the scalar of a registered line

A local candidate is determined by testing its coefficient equations.
Enumerating the residue field is polynomial because its cardinality
is part of the unary clock. Even when the test rejects every candidate
the selected sum gives exactly the prescribed zero.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle
open Quadratic
variable {G B K : Type} [AddCommGroup G] [AddCommGroup B] [Field K] [Fintype G]
variable [Fintype K] [DecidableEq K]

def eigenSum (u v : G → K) : K :=
  ∑ c : K, if ∀ x, u x = c * v x then c else 0

theorem eigenSum_read (P : Characters G B K) (v w : G → K) (a : G) (b : B)
    (l : List G) (hl : ∀ x, x ∈ l) (hn : ∑ x, w x * v x = 1) (he : P.Eigenlines v w) :
    eigenSum (fun x => P.val b x * v x) (fun x => v (x+a)) =
      P.readLine v a b l := by
  rw [P.readLine_correct v w a b hn l hl he,eigenSum]
  rw [Finset.sum_eq_single (P.expectation v w a b)]
  · split
    · rfl
    · next h => exact (show P.expectation v w a b = 0 from by
        by_contra z
        exact h (he a b z)).symm
  · intro c _ hc
    split
    · next h => exact (hc (P.eigenvalue v w a b hn h).symm).elim
    · rfl
  · simp

section Machine
variable {X : Type} {enc : X → Word} {G K : X → Type} {e : Index K} [∀ x, Field (K x)]
variable [∀ x, Fintype (G x)] [∀ x, Fintype (K x)] [∀ x, DecidableEq (K x)]

structure Equations (enc : X → Word) {G K : X → Type} (e : Index K)
    (u v : ∀ x, G x → K x) : Prop where
  entries : ∃ j : Index G, j.Clock false (fun _ => True) enc ∧
    (e.pull Sigma.fst).Item false (fun _ => True) (j.inspect enc) (fun y => u y.1 y.2) ∧
    (e.pull Sigma.fst).Item false (fun _ => True) (j.inspect enc) (fun y => v y.1 y.2)

variable {u v : ∀ x, G x → K x} (h : Equations enc e u v)
include h

omit [∀ x, Fintype (G x)] [∀ x, Fintype (K x)] [∀ x, DecidableEq (K x)] in
theorem Equations.test (b : e.RingOps false (fun _ => True) enc) {c : ∀ x, K x}
    (hc : e.Item false (fun _ => True) enc c) :
    Tests enc (fun x => ∀ i, u x i = c x * v x i) := by
  obtain ⟨j,t,a,d⟩ := h.entries
  apply j.all t
  exact a.eq ((b.read Sigma.fst j.origin).mul (hc.read Sigma.fst j.origin) d)

omit [∀ x, Field (K x)] [∀ x, Fintype (G x)] [∀ x, Fintype (K x)] [∀ x, DecidableEq (K x)] in
theorem Equations.read {Y : Type} {code : Y → Word} (r : Y → X)
    (hr : Computes code (fun y => enc (r y))) :
    Equations code (e.pull r) (fun y => u (r y)) (fun y => v (r y)) := by
  obtain ⟨j,t,a,d⟩ := h.entries
  let q := j.pull r
  let z := fun y : (x : Y) × G (r x) => (⟨r y.1,y.2⟩ : (i : X) × G i)
  have hz : Computes (q.inspect code) (fun y => j.inspect enc (z y)) :=
    (hr.read Sigma.fst q.origin).field q.element
  exact ⟨⟨q,t.read r hr,a.read z hz,d.read z hz⟩⟩

theorem Equations.select (b : e.RingOps false (fun _ => True) enc) :
    e.Item false (fun _ => True) enc (fun x => eigenSum (u x) (v x)) := by
  unfold eigenSum
  apply b.sum (d := e) b.clock
  have a := b.read Sigma.fst e.origin
  have t := (h.read Sigma.fst e.origin).test a e.element
  exact Tape.choose t e.element.tape a.zero.tape

end Machine
end Holant.Oracle
