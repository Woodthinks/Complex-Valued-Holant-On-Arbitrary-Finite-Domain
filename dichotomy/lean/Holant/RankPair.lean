import Holant.RankCorner
import Holant.RankSide
import Holant.CookEmbed

/-! Two copies of a single physical wire use the same inclusion and
retraction. The identity is their tensor square. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Rank
open Matrix Cook
open scoped Kronecker
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {R : Submonoid (Mat Y)} {P Q : Mat Y} {A : Matrix Y X ℂ}

omit [DecidableEq X] [DecidableEq Y] in
theorem embed_sides (i j : Mat Y) (A : Matrix Y X ℂ) (B : Matrix X Y ℂ)
    (M : Mat (X × X)) :
    TwoWire.embed (i*A) (B*j) M = (i ⊗ₖ i) * TwoWire.embed A B M * (j ⊗ₖ j) := by
  simp only [TwoWire.embed,Matrix.mul_kronecker_mul,Matrix.mul_assoc]

namespace Wire
variable (w : Wire R P Q)
include w

theorem left (e : Aᴴ*A = 1) (p : P = A*Aᴴ) :
    Aᴴ * w.j * (w.i * A) = 1 := by
  rw [Matrix.mul_assoc,← Matrix.mul_assoc w.j,w.ji,p,Matrix.mul_assoc A,e,
    Matrix.mul_one,e]

omit [DecidableEq X] in
theorem right (p : P = A*Aᴴ) : w.i*A * (Aᴴ*w.j) = Q := by
  rw [Matrix.mul_assoc,← Matrix.mul_assoc A,← p,w.pj,w.ij]

theorem undo (e : Aᴴ*A = 1) (p : P = A*Aᴴ) (M : Mat (X × X)) :
    (w.j ⊗ₖ w.j) * TwoWire.embed (w.i*A) (Aᴴ*w.j) M * (w.i ⊗ₖ w.i) =
    TwoWire.embed A Aᴴ M := by
  rw [← embed_sides,← Matrix.mul_assoc w.j,w.ji,Matrix.mul_assoc Aᴴ,w.ji,p,
    Matrix.mul_assoc A,e,Matrix.mul_one,← Matrix.mul_assoc Aᴴ,e,Matrix.one_mul]

theorem doubled {T : Submonoid (Mat (Y × Y))} (e : Aᴴ*A = 1) (p : P = A*Aᴴ)
    (ha : Entries A) (hq : Q ⊗ₖ Q ∈ T) :
    Retraction T ((w.i*A) ⊗ₖ (w.i*A)) ((Aᴴ*w.j) ⊗ₖ (Aᴴ*w.j)) := by
  have hi : Entries (w.i*A) := Entries.product w.ia ha
  have hj : Entries (Aᴴ*w.j) := ha.adj.product w.ja
  exact ⟨by rw [← Matrix.mul_kronecker_mul,w.left e p,Matrix.one_kronecker_one],
    by rw [← Matrix.mul_kronecker_mul,w.right p]; exact hq,hi.pair hi,hj.pair hj⟩

end Wire

omit [DecidableEq Y] in
theorem iso_nonzero [Nonempty X] (e : Aᴴ*A = 1) : A*Aᴴ ≠ 0 := by
  intro hz
  have h : A = 0 := by
    have z := congrArg (fun M => M*A) hz
    change A*Aᴴ*A = 0*A at z
    rwa [Matrix.mul_assoc,e,Matrix.mul_one,Matrix.zero_mul] at z
  rw [h,Matrix.mul_zero] at e
  exact zero_ne_one e

end Holant.Rank
