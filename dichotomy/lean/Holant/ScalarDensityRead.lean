import Holant.ScalarChannel
import Holant.ClassicalSignal
import Holant.ClassicalPhysical

/-! Inserting controls on the matrix placements reads the doubled
contraction in the classical family. This uses one physical density
per vertex and the same edge order as the primal contraction. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace Holant.Many.Local
open Matrix Pauli Pauli.Change Pauli.Assembly Cook.Directed Channel
open scoped Classical Kronecker

variable {C D W E : Type} {I : W → Type} [Fintype E] [DecidableEq E]
  [Fintype W] [DecidableEq W] [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  (pin : (Σ v,I v) ≃ E × Bool) (P : E → Placement C D D) (Q : ∀ v,I v → Placement C D D)
  (f : ∀ v, (I v → D) → ℂ)

theorem tensor_density_available (H : Pauli.Physical S) (h : Tied pin P Q)
    (hf : ∀ v, Available (Q v) S (f v)) :
    ((arena P).pair (arena P).dual).Allows S (Channel.outer (tensor pin f)) := by
  have hw := kron_gate (P := fun v => arena (Q v)) H
    (fun v => vecMulVec (f v) (star (f v))) hf
  have hq := (incidence_order pin P Q h).move hw
  refine Eq.mp (congrArg (((arena P).pair (arena P).dual).Allows S) ?_) hq
  ext ⟨a,b⟩ ⟨c,d⟩
  change (∏ v, f v (layout pin (a,b) v) * star (f v (layout pin (c,d) v))) =
    (∏ v, f v (layout pin (a,b) v)) * star (∏ v, f v (layout pin (c,d) v))
  rw [Finset.prod_mul_distrib,star_prod]

def wireDensity : Channel.Op (E → D × D) :=
  (Channel.outer (tensor pin f)).submatrix (Assembly.zip _ _).symm (Assembly.zip _ _).symm

theorem wireDensity_available (H : Pauli.Physical S) (h : Tied pin P Q)
    (hf : ∀ v, Available (Q v) S (f v)) :
    (arena (fun e => Pauli.Physical.matrices (P e))).Allows S (wireDensity pin f) := by
  have he := (arena_pair P (fun e => (P e).dual)).inverse.move (tensor_density_available pin P Q f H h hf)
  exact he

theorem displayed_density (H : Pauli.Physical S) (h : Tied pin P Q)
    (hf : ∀ v, Available (Q v) S (f v))
    {J : Type} [Fintype J] {B : J → Channel.Op (E → D × D)}
    (b : Display.Code S (arena fun e => Pauli.Physical.matrices (P e)) B) :
    (arena (fun e => Pauli.Physical.matrices (P e))).Allows S
      (Display.diag B (fun j => trace (B j * wireDensity pin f))) :=
  b.read_trace H (wireDensity_available pin P Q f H h hf)

end Holant.Many.Local
