import Holant.ScalarWiring
import Holant.ScalarReadout

/-! The tensor of local kets, with a conjugate copy, is a permitted
return on the doubled source placement. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace Holant.Many.Local
open Matrix Pauli Pauli.Change Pauli.Assembly Cook.Directed Cook.Directed.Bundle Finset
open scoped Classical Kronecker
variable {C D W E : Type} {I : W → Type} [Fintype E] [DecidableEq E]
    [Fintype W] [DecidableEq W] [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
    (pin : (Σ v,I v) ≃ E × Bool)
    (P : E → Placement C D D) (Q : ∀ v,I v → Placement C D D)

variable [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} (f : ∀ v,(I v → D) → ℂ)

theorem tensor_return (H : Physical S) (h : Tied pin P Q)
    (hf : ∀ v, Available (Q v) S (f v)) :
    ((arena P).pair (arena P)).Allows S ((tensor pin f) ⊗ₖ (tensor pin f)ᴴ) := by
  have hw := kron_gate (P := fun v => arena (Q v)) H
    (fun v => vecMulVec (f v) (star (f v))) (fun v => hf v)
  have hq := ((incidence_order pin P Q h).move hw).turn
  refine Eq.mp (congrArg (((arena P).pair (arena P)).Allows S) ?_) hq
  ext ⟨a,b⟩ ⟨c,d⟩
  change (∏ v, f v (layout pin (a,c) v) * star (f v (layout pin (d,b) v))) =
    (∏ v, f v (layout pin (a,c) v)) * star (∏ v, f v (layout pin (d,b) v))
  rw [Finset.prod_mul_distrib,star_prod]

theorem tensor_phases (H : Physical S) (h : Tied pin P Q)
    (hf : ∀ v, Available (Q v) S (f v)) {J : Type} [Fintype J]
    {A : J → Channel.Op (E → D)} (ha : Display.Code S (arena P) A)
    (hl : ∃ j, trace (A j * tensor pin f) ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ n ≤ Fintype.card J ∧
      (arena P).Allows S (Display.diag A (fun j => trace (A j * tensor pin f) ^ n)) :=
  ha.phase_power H (tensor_return pin P Q f H h hf) hl

end Holant.Many.Local
