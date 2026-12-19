import Holant.PassageReverse
import Holant.TransportProjection

/-! A density and its commuting real signals on each active space.
A path records a physical channel realizing both directions of the signal map. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Passage
open Matrix Channel Cook.Directed Conditional Holant.Channel.Passage
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {C D B J : Type} [Fintype C] [DecidableEq C] [Fintype D]
    [DecidableEq D] [Nonempty D] {base : Bundle C} {S : Set (Gate base D)}
    [Fintype B] [DecidableEq B]
    {X E : J → Type} [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)]
    [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℝ (E j)]
    [∀ j, FiniteDimensional ℝ (E j)]

structure Wire (C D B X E : Type) [Fintype B] [Fintype X] [DecidableEq X] where
  P : Placement C D B
  U : Matrix B X ℂ
  iso : Uᴴ * U = 1
  rho : Op X
  pos : rho.PosDef
  mass : trace rho = 1
  symmetric : rhoᵀ = rho
  signal : E → Op X
  flip : ∀ x, (signal x)ᵀ = signal x
  faithful : Function.Injective signal

namespace Wire
variable {Y F : Type} [Fintype Y] [DecidableEq Y] (A : Wire C D B Y F)

def place (b : Bool) := if b then A.P.dual else A.P
def frame (b : Bool) := if b then bar A.U else A.U

omit [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
    [DecidableEq B] in
theorem isometry (b : Bool) : (A.frame b)ᴴ * A.frame b = 1 := by
  cases b
  · exact A.iso
  exact bar_iso A.iso

omit [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
    [DecidableEq B] in
theorem opposite (b : Bool) : A.place (!b) = (A.place b).dual := by
  cases b
  · rfl
  exact (double_dual A.P).symm

omit [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
    [DecidableEq B] in
theorem mirror (b : Bool) : A.frame (!b) = bar (A.frame b) := by
  cases b
  · rfl
  exact (bar_bar A.U).symm

end Wire

structure Path (S : Set (Gate base D)) (A : ∀ i, Wire C D B (X i) (E i))
    {i j : J} (T : E j →ₗ[ℝ] E i) where
  l : Bool
  r : Bool
  K : Type
  [fin : Fintype K]
  V : K → Matrix (X i) (X j) ℂ
  allowed : Allowed S ((A i).place l) ((A j).place r) ((A i).frame l) ((A j).frame r) V
  first : sigma V = (A i).rho
  second : sigma (adj V) = (A j).rho
  moves : ∀ x, phi V ((A j).signal x) = (A i).signal (T x)
  back : ∀ x, phi (adj V) ((A i).signal x) = (A j).signal (LinearMap.adjoint T x)

attribute [instance] Path.fin

end Holant.Pauli.Passage
