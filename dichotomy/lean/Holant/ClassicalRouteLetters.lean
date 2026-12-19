import Holant.ClassicalRouteSchedule
import Holant.ClassicalRouteNames

/-!
# Realizations on whole local alphabets

Incompatible visits evaluate to the zero map. Compatible visits
compose normally. Orthogonality of endpoint sectors makes these
two operations identical to ordinary matrix multiplication, even
before selecting a consistent instance assignment.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed ClassicalSum.Cycle Oracle.Transfer
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Route

open Transition

variable {α D X : Type} [Fintype α] [DecidableEq α] [Fintype D] [DecidableEq D]
  [Nonempty D] {G : Bundle α} {S : Set (Gate G D)}
  {b d : ℕ} {A : Schedule X b d ℂ}

def read : Option (Key b d ℂ) → Box d ℂ
  | none => 0
  | some x => x.2.2

namespace Lists

variable (L : Lists S A)

def Compatible : Prop := ∀ i x y, x ≠ y → L.E i x * L.E i y = 0

def payload (A : Schedule X b d ℂ) (i : Fin (A.steps+1)) (j : A.Label i) :=
  (A.key i j).2.2

omit [DecidableEq D] [Nonempty D] in
theorem Compatible.unique {L : Lists S A} (c : L.Compatible) {i} {u v}
    (h : A.Reaches i u) (g : A.Reaches i v) (e : u.2.2 = v.2.2) : u = v := by
  obtain ⟨_,_,t⟩ := L.product h
  obtain ⟨_,_,s⟩ := L.product g
  rw [e] at t
  obtain ⟨a,b⟩ := endpoints (c 0) (c i) t s
  exact Prod.ext a (Prod.ext b e)

include L
omit [DecidableEq D] [Nonempty D] in
theorem payload_live (i : Fin (A.steps+1)) (j : A.Label i) :
    payload A i j ≠ 0 := by
  obtain ⟨_,_,h⟩ := L.product (A.reaches i j)
  exact map_live h

omit [DecidableEq D] [Nonempty D] in
theorem read_normal (i : Fin (A.steps+1)) {u : Option (Key b d ℂ)}
    (h : ∀ z, u = some z → A.Reaches i z) : Normalized (read u) := by
  cases u with
  | none => exact fun hn => (hn rfl).elim
  | some z =>
    obtain ⟨_,_,t⟩ := L.product (h z rfl)
    exact normalized_step t

omit [DecidableEq D] [Nonempty D] in
theorem read_iff (c : L.Compatible) {i : Fin (A.steps+1)} {u : Option (Key b d ℂ)}
    (h : ∀ z, u = some z → A.Reaches i z) (j : A.Label i) :
    read u = payload A i j ↔ u = some (A.key i j) := by
  cases u with
  | none => exact iff_of_false (L.payload_live i j).symm (by simp)
  | some z =>
    exact ⟨fun e => congrArg some (c.unique (h z rfl) (A.reaches i j) e),fun e =>
      by rw [Option.some.inj e]; rfl⟩

omit [DecidableEq D] [Nonempty D] in
theorem coverage (c : L.Compatible) {i : Fin (A.steps+1)}
    {I : Type} (f : I → Option (Key b d ℂ))
    (h : ∀ z, A.Reaches i z ↔ ∃ t, f t = some z) :
    Covers (fun t => read (f t)) (payload A i) := by
  refine ⟨fun x y e => A.run.unique i (c.unique (A.reaches i x) (A.reaches i y) e),
    L.payload_live i,?_,?_⟩
  · intro j
    obtain ⟨t,ht⟩ := (h _).mp (A.reaches i j)
    exact ⟨t,congrArg read ht⟩
  intro t ht
  cases he : f t with
  | none => exact (ht (congrArg read he)).elim
  | some z =>
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp
      ((A.reaches_iff _ _).mp ((h z).mpr ⟨t,he⟩))
    have hk : A.key i j = z := hj
    exact ⟨j,by rw [payload,hk];exact (congrArg read he).symm⟩

omit [DecidableEq D] [Nonempty D] in
theorem attach_read (c : L.Compatible) (i : Fin A.steps) {u : Key b d ℂ}
    (h : A.Reaches i.castSucc u) {y : Option (Key b d ℂ)}
    (hy : ∀ v, y = some v → v ∈ A.options i) :
    read (y.bind (attach u)) = u.2.2 * read y := by
  cases y with
  | none => simp [read]
  | some v =>
    simp only [Option.bind_some,attach]
    split
    · rfl
    next he =>
      obtain ⟨_,_,t⟩ := L.product h
      obtain ⟨_,_,s⟩ := L.entry i v (hy v rfl)
      have hz := anchor_orth (c i.castSucc _ _ he)
      change 0 = u.2.2 * v.2.2
      rw [← last_anchor t,← s.anchor,Matrix.mul_assoc,← Matrix.mul_assoc _ _ v.2.2,
        hz,Matrix.zero_mul,Matrix.mul_zero]

end Lists

end Route

end Holant.Pauli

