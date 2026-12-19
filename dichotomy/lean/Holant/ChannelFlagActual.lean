import Holant.ChannelFlagContained
import Holant.ChannelFlagPriced
import Holant.ChannelFlagSpinReadout

/-!
# Spectral tests named by the actual eigenvalues

The observers are chosen before normalizing the scalar phases of the
total labels. Because all other labels determine the missing one,
each one-port marginal is unchanged by a unit phase per total tuple.
This lets the finite palette, chosen later, certify the original list.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Holant.Channel.Filtration
open Pauli Matrix Finset
open scoped Classical

namespace Local
open Change Change.Bundle
variable {D I : Type} [Fintype D] [DecidableEq D] [Nonempty D] [Fintype I] [DecidableEq I]
     {p : I → D → D} {h z : Data ℂ I D}

omit [DecidableEq D] in
theorem Determined.phase (hh : Determined p h)
    (a : Data ℂ I D) (ha : ∀ t,star (a t) * a t = 1)
    (he : ∀ x,z x = a (labels p x) * h x) (i : I) :
    reduced z (focus D i) = reduced h (focus D i) := by
  ext u v
  simp only [reduced_entry _ (focus D i) (rest D i) rfl]
  refine sum_congr rfl fun t _ => ?_
  let x := (cut D i).symm (u,t)
  let y := (cut D i).symm (v,t)
  change z x * star (z y) = h x * star (h y)
  rw [he,he,star_mul]
  by_cases hx : h x = 0
  · simp [hx]
  by_cases hy : h y = 0
  · simp [hy]
  have hw : (rest D i).read x = (rest D i).read y :=
    ((focus D i).read_split _ rfl u t).2.trans ((focus D i).read_split _ rfl v t).2.symm
  have eq (j) (hj : j ≠ i) : p j (x j) = p j (y j) :=
    congrArg _ (((rest D i).eq _ _).mp hw j (by simp [hj]))
  have et : labels p x = labels p y := by
    funext j
    by_cases hj : j = i
    · subst j
      exact hh i x y hx hy eq
    exact eq j hj
  rw [et]
  calc
    _ = star (a (labels p y)) * a (labels p y) * (h x * star (h y)) := by ring
    _ = _ := by rw [ha,one_mul]

end Local

namespace Spectra
open Cook.Directed
open Holant.Channel.Filtration.Physical (Input)
variable {C D V : Type} {I : V → Type} [Fintype D] [DecidableEq D] [Nonempty D]
    [Fintype V] [∀ u,Fintype (I u)] [∀ u,DecidableEq (I u)]

def actual (f : Input ℂ D I) :=
  {z : ℂ | ∃ w i,z ∈ spectrum ℂ (Change.reduced (f w) (Local.focus D i)) ∧ z ≠ 0}

variable [Fintype C] [DecidableEq C] {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
    {N : Sites S I (fun _ => D)} {Z : Set ℂ} {f : Input ℂ D I} {n : ℕ}

theorem initial (hf : N.Prepared f n Z) : N.Prepared f n (actual f) :=
  {hf with spectra := fun w i _ hz hn => ⟨w,i,hz,hn⟩}

theorem selection (H : Holant.Pauli.Physical S) (hf : N.Prepared f n Z) :
    ∃ W : N.Selection, W.CompleteAt f ∧ W.ReplayedAt
      (N.observers f n (actual f) (ReplayOp.position D)) (ReplayOp.position D) f :=
  Sites.Selection.universal H (initial hf) _

end Spectra
end Holant.Channel.Filtration

namespace Holant.Many.Restart.ChartEntry
open Channel.Filtration Channel.Filtration.ReplayOp
open Channel.Filtration.Physical (Input kind)
open Descent Matrix Pauli
open scoped Classical

variable {C D W k : Type} {I : W → Type} [Field k] [Fintype C] [DecidableEq C]
    [Fintype D] [DecidableEq D] [Nonempty D] [Fintype W] [DecidableEq W]
    [∀ u,Fintype (I u)] [∀ u,DecidableEq (I u)] {v : Place k}
    {pin : (Σ u,I u) ≃ C × Bool} {X : Input v.A D I}
    {d : Data v pin X} {p b : ℕ} {M : Finset ℂ} (m : ChartEntry d p b M)

theorem scans (hv : Large v D b M) {f : Input ℂ D I} {U : (Σ w,I w) → Matrix D D ℂ}
    (hu : ∀ t,(U t)ᴴ * U t = 1) (a : Input ℂ D I)
    (ha : ∀ w t,star (a w t) * a w t = 1)
    (he : ∀ w x,(Spin.M U w *ᵥ f w) x =
      a w (kind pin (m.r.refined pin) w x) * complexify v m.h w x) :
    Spectra.Good (ReplayOp.Good v)
      (Mass.scan (Sites.budget (Fintype.card D) b) (Spectra.actual f)) := by
  let z : Input ℂ D I := fun w => Spin.M U w *ᵥ f w
  have he' (w : W) (i : I w) : Spectra.In (Spectra.margins D b M)
      (Change.reduced (z w) (Channel.Filtration.Local.focus D i)) := by
    rw [(m.determined w).phase (z := z w) (a w) (ha w) (he w)]
    exact m.margins w i
  have hi : Spectra.Included (Spectra.actual f) (Spectra.margins D b M) := by
    rintro t ⟨w,i,ht,hn⟩
    exact Spin.spectra (f := f) hu (fun _ => rfl) he' w i t ht hn
  intro t ht hn
  exact hv.scans t (hi.scan _ ht) hn

end Holant.Many.Restart.ChartEntry
