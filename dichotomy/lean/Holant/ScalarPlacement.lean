import Holant.ScalarLift
import Holant.ScalarChannel
import Holant.ScalarBlock

/-! A single return acts jointly on all labels of the cover.
The power needed to read its trace is bounded by the number
of joint labels, independently of the sizes of their sectors. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Holant.Pauli.Sites.Selection
open ClassicalSum
open Matrix Finset Channel Conditional Gauge Corners Mixing Interpolation Change Assembly
attribute [local instance] tupleSort Family.tupleEq
open Cook.Directed
open scoped MatrixOrder ComplexOrder Classical
variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} (W : N.Selection) (r : N.Toral) [DecidableEq D]


open Many.Local PhaseFlow
variable {E Z : Type} [Fintype E] [DecidableEq E] [Fintype Z] [DecidableEq Z]
    {U : Z → Type} [∀ z,Fintype (U z)] [∀ z,DecidableEq (U z)]
    (pin : (Σ z,U z) ≃ E × Bool) (s : E → Σ v,I v)
    (Q : ∀ z,U z → Placement C D D) (f : ∀ z,(U z → D) → ℂ)

def register (y : Tuple W.J s) : Channel.Op (E → D) :=
  kron (fun e => (W.item (s e)).E (y e))

def spectral (y : Tuple W.J s) :=
  trace (W.register s y * tensor pin f)

theorem spectral_gate (H : Physical S) (h : Tied pin (fun e => N.position (s e)) Q)
    (hf : ∀ z, Available (Q z) S (f z)) (hl : ∃ x, W.spectral pin s f x ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ m ≤ Fintype.card (Tuple W.J s) ∧
      (W.catalog.family H).has s (fun x => W.spectral pin s f x ^ m) := by
  obtain ⟨m,hm,hb,he⟩ := tensor_phases pin (fun e => N.position (s e)) Q f
    H h hf (A := W.register s) (W.catalog.joint H s) hl
  refine ⟨m,hm,hb,W.catalog.displayed H ?_⟩
  let t₀ := ‹Fintype E›
  let d₀ := ‹DecidableEq E›
  intro t d
  have eq : t = t₀ := Subsingleton.elim _ _
  subst t
  have ed : d = d₀ := Subsingleton.elim _ _
  subst d
  exact he

end Holant.Pauli.Sites.Selection
