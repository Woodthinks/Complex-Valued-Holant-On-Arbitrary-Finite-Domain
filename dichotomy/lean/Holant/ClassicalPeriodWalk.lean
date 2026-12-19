import Holant.ClassicalPeriodSplice

/-!
# Unbounded path lengths from a single physical display

The powers, rectangle and comparison hypotheses of a periodic cut
follow from the two full projections of a single displayed relation.
-/

set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed ClassicalSum.Cycle
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Route

open Conditional Display Transition

variable {X α D J : Type} [Fintype X] [DecidableEq X] [Fintype α] [DecidableEq α]
  [Fintype D] [DecidableEq D] [Nonempty D] {G : Bundle α} {S : Set (Gate G D)}
  {U : Placement α D X} {P : J → Op X} {r s : J → J → Map X X → Prop}


def walk (r : J → J → Map X X → Prop) : ℕ → J → J → Map X X → Prop
  | 0 => fun x y A => x = y ∧ A = 1
  | n+1 => splice (walk r n) r

theorem walk_one : walk r 1 = r := by
  funext x y A
  apply propext
  constructor
  · rintro ⟨z,B,C,⟨h,rfl⟩,hc,rfl⟩
    rw [Matrix.one_mul,h]
    exact hc
  intro ha
  exact ⟨x,1,A,⟨rfl,rfl⟩,ha,(Matrix.one_mul _).symm⟩

theorem walk_add (m n : ℕ) : walk r (m+n) = splice (walk r m) (walk r n) := by
  induction n with
  | zero =>
    funext x y A
    apply propext
    constructor
    · intro ha
      exact ⟨y,A,1,ha,⟨rfl,rfl⟩,(Matrix.mul_one _).symm⟩
    rintro ⟨z,B,C,hb,⟨e,rfl⟩,rfl⟩
    rw [Matrix.mul_one,← e]
    exact hb
  | succ n ih =>
    change splice (walk r (m+n)) r = splice (walk r m) (splice (walk r n) r)
    rw [ih]
    funext x y A
    apply propext
    constructor
    · rintro ⟨z,B,C,⟨u,U,V,hu,hv,rfl⟩,hc,rfl⟩
      exact ⟨u,U,V*C,hu,⟨z,V,C,hv,hc,rfl⟩,Matrix.mul_assoc _ _ _⟩
    rintro ⟨u,B,C,hb,⟨z,U,V,hu,hv,rfl⟩,rfl⟩
    exact ⟨z,B*U,V,⟨u,B,U,hb,hu,rfl⟩,hv,(Matrix.mul_assoc _ _ _).symm⟩

namespace Rows

variable (L : Rows S U P r) (H : Physical S) (h : Sectors P)

include L H h in
theorem paths {n : ℕ} (hn : 0 < n) : Nonempty (Rows S U P (walk r n)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : n = 0
    · rw [he,walk_one]
      exact ⟨L⟩
    obtain ⟨K⟩ := ih (by omega)
    exact ⟨K.product L H h⟩

variable [Fintype J] [DecidableEq J]
    (hf : ∀ x, ∃ y A, r x y A) (hb : ∀ y, ∃ x A, r x y A)

include L H h hf hb in
theorem relation : Powers (fun n x y => ∃ A, walk r n x y A) where
  zero x := ⟨1,rfl,rfl⟩
  add m n x z := by
    rw [walk_add]
    constructor
    · rintro ⟨A,y,B,C,hb,hc,rfl⟩
      exact ⟨y,⟨B,hb⟩,⟨C,hc⟩⟩
    rintro ⟨y,⟨B,hb⟩,⟨C,hc⟩⟩
    exact ⟨B*C,y,B,C,hb,hc,rfl⟩
  forward x := by rw [walk_one]; exact hf x
  backward y := by rw [walk_one]; exact hb y
  rectangle := by
    intro n hn
    obtain ⟨K⟩ := L.paths H h hn
    exact K.rectangle H h

def cut (L : Rows S U P r) (H : Physical S) (h : Sectors P)
    (hf : ∀ x, ∃ y A, r x y A) (hb : ∀ y, ∃ x A, r x y A) :
    Cut S U P where
  walk := Route.walk r
  powers := L.relation H h hf hb
  append := by
    intro m n x y z A B ha hb
    rw [walk_add]
    exact ⟨y,A,B,ha,hb,rfl⟩
  control := by
    intro n x y A B hn ha hb
    obtain ⟨K⟩ := L.paths H h hn
    exact K.comparable ha hb
  transfer := by
    intro n x y A hn ha
    obtain ⟨K⟩ := L.paths H h hn
    exact K.transfer ha

end Rows

end Route

end Holant.Pauli

