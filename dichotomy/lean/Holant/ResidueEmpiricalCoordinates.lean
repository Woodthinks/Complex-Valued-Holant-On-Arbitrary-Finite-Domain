import Holant.ResidueIncidenceMagnitude
import Holant.ScalarUniformOrderedMenus

/-! Relate the unmarked numerical tensor to the integral empirical ket
using the paired wire changes and the individual toral factors. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace Holant.Many.Restart.EmpiricalScan.NormalModel
open Channel.Filtration Descent
open Channel.Filtration.Physical (Input)
open scoped Classical

variable {C D W k : Type} {I : W → Type} [Field k] [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype W] [DecidableEq W]
  [∀ u,Fintype (I u)] [∀ u,DecidableEq (I u)]
  {pin : (Σ u,I u) ≃ C × Bool} {b : ℕ} {M : Pauli.FiniteForm.Menu} {L : Finset ℂ}
  {extra : Set ℂ} {y : Input k D I} (n : NormalModel pin b M L extra y)

def empiricalGauge (w : W) : Physical.Group k (I w) D :=
  fun i => Smith.diagUnit (fun x =>
    let z := n.scan.r.refined pin (Physical.edge pin w i) x
    Units.mk0 _ (n.scanIncidenceUnit_live w i z))

theorem by_empiricalGauge :
    ∃ a : W → k, (∀ w,a w ≠ 0) ∧ ∀ w, y w =
      a w • Local.action (Local.plain (n.empiricalGauge w)) (reduce n.place n.empiricalPrimal w) := by
  obtain ⟨a,ha,h⟩ := n.empirical_residue_coordinates
  refine ⟨a,ha,fun w => funext fun x => ?_⟩
  change y w x = a w * Local.action (fun i => Matrix.diagonal (fun x =>
    n.place.reduce (n.scanIncidenceUnit w i (n.scan.r.refined pin (Physical.edge pin w i) x))))
      (reduce n.place n.empiricalPrimal w) x
  rw [Local.diagonal_action,← mul_assoc]
  exact h w x

end Holant.Many.Restart.EmpiricalScan.NormalModel

namespace Holant.Oracle.Modular
open Channel.Filtration Descent Many.Restart
open scoped Classical

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] {F : Alphabet D}
  {G : Instance F} {k : Type} [Field k] {p b : ℕ} {M : Pauli.FiniteForm.Menu}
  {P : Finset ℂ} {E : Set ℂ} {t : Physical.Input k D (ports G)}

theorem Normalizes.ordered_empirical_coordinates
    (h : Normalizes (fun _L [_] w =>
      ∃ m : EmpiricalScan.NormalModel (Many.ends G) b M P E w,
        m.Ordered (graphScanPriority G b (Fintype.card D))
          (graphScanPriority_earlier G b (Fintype.card D))) t p)
    (hn : Physical.pack (Many.ends G) t ≠ 0) :
    ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (_ : CharP L p)
      (j : k →+* L) (w : Physical.Input L D (ports G))
      (m : EmpiricalScan.NormalModel (Many.ends G) b M P E w)
      (u : Physical.Group L (Many.Color G) D) (a : Fin G.vertices → L),
      m.Ordered (graphScanPriority G b (Fintype.card D))
          (graphScanPriority_earlier G b (Fintype.card D)) ∧
      (∀ v, a v ≠ 0) ∧ ∀ v, (fun z => j (t v z)) = a v •
        Local.action (Local.plain (Physical.atVertex (Many.ends G) u v * m.empiricalGauge v))
          (Descent.reduce m.place m.empiricalPrimal v) := by
  obtain ⟨L,field,closed,char,j,w,⟨m,order⟩,u,c,hc,_,he⟩ := h.local_frames hn
  obtain ⟨a,ha,h⟩ := m.by_empiricalGauge
  refine ⟨L,field,closed,char,j,w,m,u,fun v => c v * a v,order,fun v => mul_ne_zero (hc v) (ha v),?_⟩
  intro v
  funext z
  rw [he,← Physical.at_action,h v,Local.action_smul,← Local.action_plain]
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc]

end Holant.Oracle.Modular
