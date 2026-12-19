import Holant.ChannelFlagBooksEdge
import Holant.ChannelFlagChange

/-! The paired sector phases are a diagonal, weight-preserving postcomposition. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace Holant.Pauli.Sites.Selection
open Matrix Finset Channel Gauge Cook.Directed Conditional Slot Change Assembly
open Channel.Filtration.Controlled
open scoped Classical
variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral}

open Channel.Filtration Channel.Filtration.ReplayOp
open Holant.Pauli.Torus
variable [DecidableEq D] {W : N.Selection} {A : W.Diagonal r} {F : W.Slots}
    {pin : (Σ s,I s) ≃ C × Bool}


open Channel.Filtration.Physical (Input)
open Ready.Retained Slot.Array
variable {M J : FiniteForm.Menu} {K : W.Charts M} {f : Input ℂ D I}

open Change.Torus Holant.Cartan Holant.Cartan.Network
open Channel.Filtration.Physical (kind)
open Channel.Filtration.Local (Directions)

namespace Plan

variable {P : Plan pin A F} (e : LabelPhase W pin)
variable (B : P.Viewed) (v : V) (a : W.LabelsAt v)

variable (P)


def dyad : Many.Group C D := fun c =>
  ⟨diagonal (P.sectorPhase e c),diagonal (fun d => star (P.sectorPhase e c d)),
    by rw [diagonal_mul_diagonal,← diagonal_one]
       exact congrArg diagonal (funext fun d => (mul_comm _ _).trans (P.sector_phase e c d)),
    by rw [diagonal_mul_diagonal,← diagonal_one]
       exact congrArg diagonal (funext (P.sector_phase e c))⟩

def rotate : Many.Group C D := P.dyad e * P.u

theorem rotate_respects : Channel.Filtration.Physical.Respects (r.refined pin) (P.rotate e) := by
  have ht (c : C) (u : D → ℂ) : Fiber.Stays (r.refined pin c) (diagonal u) :=
    fun x y hn => congrArg (r.refined pin c)
      (Classical.byContradiction fun hxy => hn (diagonal_apply_ne _ hxy))
  exact Channel.Filtration.Physical.Respects.mul _ (g := P.dyad e)
    (fun c => ⟨ht c _,ht c _⟩) P.preserves

theorem dyad_unitary (c : C) : Triangular.dot (P.dyad e c) = 1 := by
  change diagonal (P.sectorPhase e c) * (diagonal (P.sectorPhase e c))ᴴ = 1
  rw [diagonal_conjTranspose]
  exact (P.dyad e c).val_inv

theorem rotate_unitary (c : C) : Triangular.dot (P.rotate e c) = 1 := by
  change ((P.dyad e c).val * (P.u c).val) * ((P.dyad e c).val * (P.u c).val)ᴴ = 1
  rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (P.u c).val,
    show (P.u c).val * (P.u c).valᴴ = 1 from P.unitary c,Matrix.one_mul]
  exact P.dyad_unitary e c

def atPort (q : Σ s,I s) (d : D) :=
  Profile.readSide (pin q).2 (P.sectorPhase e (pin q).1 d)

theorem atPort_values (q : Σ s,I s) :
    matrixAtPort pin (P.dyad e) q = diagonal (P.atPort e q) := by
  cases h : (pin q).2 <;> simp [matrixAtPort,primal,atPort,Profile.readSide,dyad,h]

theorem atPort_basis (q : Σ s,I s) :
    matrixAtPort pin (P.rotate e) q =
      diagonal (P.atPort e q) * matrixAtPort pin P.u q := by
  rw [← P.atPort_values]
  simp only [matrixAtPort,primal,rotate,Pi.mul_apply,Units.val_mul]
  split
  · exact Matrix.transpose_mul _ _
  rfl

end Plan
end Holant.Pauli.Sites.Selection
