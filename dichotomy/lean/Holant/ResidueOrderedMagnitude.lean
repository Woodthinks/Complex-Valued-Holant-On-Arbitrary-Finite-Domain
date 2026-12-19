import Holant.ResidueMagnitudeModel
import Holant.ScalarUniformOrderedMenus

/-! The local magnitude comparison and the certified scan order belong to
the same normal model of the actual residue input. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace Holant.Oracle.Modular
open Channel.Filtration Descent Many.Restart
open scoped Classical

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] {F : Alphabet D}
  {G : Instance F} {k : Type} [Field k] {p b : ℕ} {M : Pauli.FiniteForm.Menu}
  {P : Finset ℂ} {E : Set ℂ} {t : Physical.Input k D (ports G)}

theorem Normalizes.ordered_magnitude_coordinates
    (h : Normalizes (fun _L [_] w =>
      ∃ m : EmpiricalScan.NormalModel (Many.ends G) b M P E w,
        m.Ordered (graphScanPriority G b (Fintype.card D))
          (graphScanPriority_earlier G b (Fintype.card D))) t p)
    (hn : Physical.pack (Many.ends G) t ≠ 0) :
    ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (_ : CharP L p)
      (j : k →+* L) (w : Physical.Input L D (ports G))
      (n : EmpiricalScan.NormalModel (Many.ends G) b M P E w) (m : n.MagnitudePair)
      (u : Physical.Group L (Many.Color G) D) (a : Fin G.vertices → L),
      n.Ordered (graphScanPriority G b (Fintype.card D))
          (graphScanPriority_earlier G b (Fintype.card D)) ∧
      (∀ v, a v ≠ 0) ∧ ∀ v, (fun z => j (t v z)) = a v •
        Local.action (Local.plain (Physical.atVertex (Many.ends G) u v * m.gauge v))
          (Descent.reduce n.place m.primal v) := by
  obtain ⟨L,field,closed,char,j,w,⟨n,order⟩,u,c,hc,_,he⟩ := h.local_frames hn
  obtain ⟨m⟩ := n.magnitude_pair
  refine ⟨L,field,closed,char,j,w,n,m,u,fun v => c v * m.a v,order,fun v => mul_ne_zero (hc v) (m.live v),?_⟩
  intro v
  funext z
  rw [he,← Physical.at_action,m.by_gauge v,Local.action_smul,← Local.action_plain]
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc]

end Holant.Oracle.Modular
