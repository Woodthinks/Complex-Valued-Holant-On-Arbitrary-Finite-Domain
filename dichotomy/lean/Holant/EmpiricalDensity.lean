import Holant.EmpiricalTilt
import Holant.EmpiricalList

/-! Turning a fitted local ket into a finite moment problem on
the eigenvalues of each reduced density. -/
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

variable {w : Directions (r.localDirections v)}

theorem output_support (w : Directions (r.localDirections v)) (x : Config (Local I N.Kept v)) :
    turn (System.localQ r.Q v) (r.output w) x ≠ 0 ↔
      turn (System.localQ r.Q v) (N.rescaled r.c v) x ≠ 0 := by
  rw [r.output_read]
  simp [ne_eq]

theorem output_represents (w : Directions (r.localDirections v)) :
    Represents (System.localQ r.Q v) (N.rescaled r.c v) (r.output w)
      (fun x => mass (System.localQ r.Q v) (r.output w) x.val) 1 :=
  ⟨one_pos,r.output_support w,fun _ => (one_mul _).symm⟩

theorem fitted_spectrum [DecidableEq D] (H : Physical S) (hw : r.fitted w) (i : I v) :
    ∃ b, Weight.Empirical.Fits (r.directions ⟨v,i⟩) (r.a ⟨v,i⟩)
      (fun x : r.tuples v => r.a ⟨v,i⟩ (x.val i)) b ∧
      Mixing.realRotate (r.Q ⟨v,i⟩) (Real.exp ∘ b ∘ r.a ⟨v,i⟩) =
        reduced (r.output w) (Change.Bundle.one _ i) := by
  obtain ⟨z,hz,he⟩ := r.output_log H w i
  obtain ⟨b,hb,heq⟩ := (r.names.names ⟨v,i⟩).factor hz
  have hu : z = b ∘ r.a ⟨v,i⟩ := funext heq
  subst z
  refine ⟨b,⟨hb.1,?_⟩,he⟩
  intro u huv
  have hd := (r.output_represents w).density i _ he
  simp only [one_mul] at hd
  refine Eq.trans ?_ (hw i u huv)
  have hp := Weight.push (letter (System.localQ r.Q v) (N.rescaled r.c v) i)
    (fun x => mass (System.localQ r.Q v) (r.output w) x.val) (u ∘ r.a ⟨v,i⟩)
  rw [funext hd] at hp
  exact hp.symm

end Toral
end Holant.Pauli.Sites
