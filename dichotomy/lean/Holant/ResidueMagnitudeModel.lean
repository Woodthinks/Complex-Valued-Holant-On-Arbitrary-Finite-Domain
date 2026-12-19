import Holant.ResidueDualToralLift
import Holant.ResidueComputedModel
import Holant.MachineScanLocalFrames

/-! The residue tensor being evaluated has a two-sided integral normal
model, with the remaining phase changes on the individual physical ends. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace Holant.Many.Restart.EmpiricalScan.NormalModel
open Channel.Filtration Descent Pauli
open Channel.Filtration.Physical (Input)
open scoped Classical

variable {C D W k : Type} {I : W → Type} [Field k] [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype W] [DecidableEq W]
  [∀ w, Fintype (I w)] [∀ w, DecidableEq (I w)]
  {pin : (Σ u,I u) ≃ C × Bool} {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ}
  {extra : Set ℂ} {y : Input k D I}

def magnitude (n : NormalModel pin b M L extra y) : Input ℂ D I := by
  let _ : CharP k n.p := n.characteristic
  exact n.fitted.magnitudeTable n.prime

structure MagnitudePair (n : NormalModel pin b M L extra y) where
  primal : Input n.place.A D I
  dual : Input n.place.A D I
  a : W → k
  live : ∀ w, a w ≠ 0
  phase : ∀ w, I w → D → kˣ
  exact_phase : ∀ w i j, (phase w i j : k) =
    n.place.unitAt n.p (n.fitted.phaseFactor w i (n.scan.r.refined pin (Physical.edge pin w i) j))
  primal_eq : complexify n.place primal = n.magnitude
  dual_eq : complexify n.place dual = fun w => star (n.magnitude w)
  output : ∀ w x, y w x =
    (a w * ∏ i, (phase w i (x i) : k)) * reduce n.place primal w x

theorem magnitude_pair (n : NormalModel pin b M L extra y) : Nonempty n.MagnitudePair := by
  let _ : CharP k n.p := n.characteristic
  obtain ⟨f,g,a,H,ha,hH,hphase,hf,hg,answer⟩ :=
    n.fitted.entry_magnitude_lifts n.prime n.rational n.conditions.admissible
  let phase (w : W) (i : I w) (x : D) : kˣ := Units.mk0 _
    (hH w i (n.scan.r.refined pin (Physical.edge pin w i) x))
  refine ⟨⟨f,g,a,ha,phase,fun w i j => hphase w i _,hf,hg,?_⟩⟩
  intro w x
  exact (congrArg (fun t : Input k D I => t w x) n.output).trans (answer w x)

namespace MagnitudePair

variable {n : NormalModel pin b M L extra y} (m : n.MagnitudePair)

def gauge (w : W) : Physical.Group k (I w) D := fun i => Smith.diagUnit (m.phase w i)

theorem by_gauge (w : W) : y w = m.a w •
    Local.action (Local.plain (m.gauge w)) (reduce n.place m.primal w) := by
  funext x
  change y w x = m.a w * Local.action (fun i => Matrix.diagonal (fun j => (m.phase w i j : k)))
    (reduce n.place m.primal w) x
  rw [Local.diagonal_action,← mul_assoc]
  exact m.output w x

end MagnitudePair
end Holant.Many.Restart.EmpiricalScan.NormalModel

namespace Holant.Oracle.Modular
open Channel.Filtration Descent Many.Restart

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] {F : Alphabet D}
  {G : Instance F} {k : Type} [Field k] {p b : ℕ} {M : Pauli.FiniteForm.Menu}
  {P : Finset ℂ} {E : Set ℂ} {t : Physical.Input k D (ports G)}

theorem Normalizes.magnitude_coordinates
    (h : Normalizes (fun _L [_] w =>
      Nonempty (EmpiricalScan.NormalModel (Many.ends G) b M P E w)) t p)
    (hn : Physical.pack (Many.ends G) t ≠ 0) :
    ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (_ : CharP L p)
      (j : k →+* L) (w : Physical.Input L D (ports G))
      (n : EmpiricalScan.NormalModel (Many.ends G) b M P E w) (m : n.MagnitudePair)
      (u : Physical.Group L (Many.Color G) D) (a : Fin G.vertices → L),
      (∀ v, a v ≠ 0) ∧ ∀ v, (fun z => j (t v z)) = a v •
        Local.action (Local.plain (Physical.atVertex (Many.ends G) u v * m.gauge v))
          (Descent.reduce n.place m.primal v) := by
  obtain ⟨L,field,closed,char,j,w,⟨n⟩,u,c,hc,_,he⟩ := h.local_frames hn
  obtain ⟨m⟩ := n.magnitude_pair
  refine ⟨L,field,closed,char,j,w,n,m,u,fun v => c v * m.a v,fun v => mul_ne_zero (hc v) (m.live v),?_⟩
  intro v
  funext z
  rw [he,← Physical.at_action,m.by_gauge v,Local.action_smul,← Local.action_plain]
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc]

end Holant.Oracle.Modular
