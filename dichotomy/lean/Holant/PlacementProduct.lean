import Holant.Placement

/-! Composition of oriented returns is a partial trace. The two
permutations at each port are complementary. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Cook.Directed
open Bundle Channel Matrix
variable {C D X : Type} {A : Bundle C}

def routeSide {Y : Type} (b : Y → Bool) : Y ⊕ Y → Y ⊕ Y
  | .inl i => if b i then .inr i else .inl i
  | .inr i => if b i then .inl i else .inr i

def transfer (b : ∀ c, A.port c → Bool) : Match (A.join A) (A.join A) :=
  fun c => (show Function.Involutive (routeSide (b c)) from by
    rintro (i|i) <;> cases e : b c i <;> simp [routeSide,e]).toPerm

theorem transfer_flip (b : ∀ c, A.port c → Bool) (x y : State A D) :
    pull (transfer b) (merge x y) = merge (flip b x y) (flip b y x) := by
  funext c p
  change merge x y c (routeSide (b c) p) = _
  rcases p with i|i <;> cases e : b c i <;> simp [routeSide,merge,flip,e]

namespace Placement

variable (P : Placement C D X)

def exit (P : Placement C D X) (c) (p : P.bundle.port c) := !(P.sign c p)

theorem exit_flip (x y : State P.bundle D) :
    flip P.exit x y = flip P.sign y x := by
  funext c p
  cases e : P.sign c p <;> simp [flip,exit,e]

theorem flip_join (x y z : State P.bundle D) :
    flip P.sign (flip P.sign x z) (flip P.sign z y) = flip P.sign x y := by
  funext c p
  cases e : P.sign c p <;> simp [flip,e]

theorem flip_cancel (x y z : State P.bundle D) :
    flip P.sign (flip P.sign z y) (flip P.sign x z) = z := by
  funext c p
  cases e : P.sign c p <;> simp [flip,e]

variable [Fintype C] [DecidableEq C] [Fintype D] [Fintype X]

theorem encode_mul (M N : Op X) :
    P.encode (M*N) = close P.bundle (relabel (transfer P.sign) (transfer P.exit)
      (together (P.encode M) (P.encode N))) := by
  ext x y
  change (M*N) (P.basis (flip P.sign x y)) (P.basis (flip P.sign y x)) = _
  rw [Matrix.mul_apply,close,Matrix.of_apply]
  symm
  apply Fintype.sum_equiv P.basis _ _
  intro z
  simp only [relabel,Matrix.submatrix_apply,transfer_flip,exit_flip]
  change P.encode M (flip P.sign x z) (flip P.sign z y) *
    P.encode N (flip P.sign z x) (flip P.sign y z) = _
  simp only [encode,reversePorts,Matrix.of_apply,Matrix.submatrix_apply,flip_join,flip_cancel]

theorem Allows.mul {P : Placement C D X} {M N : Op X} {S : Set (Gate A D)}
    (h : P.Allows S M) (g : P.Allows S N) : P.Allows S (M*N) := by
  rw [Allows,encode_mul]
  exact ((OpenCone.together h g).relabel _ _).close

end Placement
end Holant.Cook.Directed
