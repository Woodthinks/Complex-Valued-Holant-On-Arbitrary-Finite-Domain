import Holant.EmpiricalDensity
import Holant.EmpiricalRead

/-! A single empirical tilt per vertex simultaneously bounds every
port spectrum. Only the domain, arity bound and the list of allowed
diagonal subspaces enter the bound. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Holant.Pauli.Sites
open Matrix Channel Cook.Directed Conditional Change Assembly Gauge
open Holant.Pauli.Torus
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {A : Cook.Directed.Bundle C} {S : Set (Gate A D)}
  [Fintype V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  [Nonempty D] (N : Sites S I (fun _ => D))

namespace Toral
open Holant.Cartan.Network
variable {N} (r : N.Toral) {J : Type} (pin : (Σ v,I v) ≃ J × Bool)

open Change.Torus Holant.Cartan Finset


open Channel.Filtration.Local

variable {v : V}

theorem rows_le {k : ℕ} (hk : Fintype.card (I v) ≤ k) :
    Fintype.card (r.tuples v) ≤ Fintype.card D ^ k := by
  have h : Fintype.card (r.tuples v) ≤ Fintype.card (I v → D) :=
    Fintype.card_le_of_injective (fun x : r.tuples v => N.codeWord v x.val)
      (fun _ _ e => Subtype.ext ((N.codeWord v).injective e))
  rw [Fintype.card_fun] at h
  exact h.trans (Nat.pow_le_pow_right Fintype.card_pos hk)

open Channel.Filtration.Spectra
variable [DecidableEq D] (H : Physical S) {k : ℕ}
  {B : Set (Submodule ℝ (D → ℝ))} (hb : ∀ p, r.directions p ∈ B)
include H hb

theorem single_bound {w : Directions (r.localDirections v)}
    (hw : r.fitted w) (hk : Fintype.card (I v) ≤ k) (i : I v) :
    In (Weight.Empirical.list B (Fintype.card D) (Fintype.card D ^ k))
      (reduced (r.expanded w) (Change.Bundle.one (fun _ : I v => D) i)) := by
  obtain ⟨b,hf,he⟩ := r.fitted_spectrum H hw i
  exact r.expanded_list w i _ he fun x => hf.mem (hb _)
    (Fintype.card_le_of_injective _ (N.code ⟨v,i⟩).injective) (r.rows_le hk) x

theorem preparation (hk : ∀ v, Fintype.card (I v) ≤ k) :
    ∃ w : ∀ v, Directions (r.localDirections v), (∀ v, r.fitted (w v)) ∧
      N.Prepared (fun v => r.expanded (w v)) (budget (Fintype.card D) k)
        (Weight.Empirical.list B (Fintype.card D) (Fintype.card D ^ k)) := by
  choose w hw using r.fit
  exact ⟨w,hw,prepare (fun v => (r.output_available H (w v)).source)
    (fun v => r.expanded_support (w v)) (fun v => r.single_bound H hb (hw v) (hk v)) hk⟩

end Toral
end Holant.Pauli.Sites
