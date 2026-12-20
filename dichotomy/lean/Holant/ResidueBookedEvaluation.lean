import Holant.ScalarBookedData
import Holant.ResidueTerminalPrimal

/-! Use one choice of the closed residue model for both the executable
scan and the structural book retained by descent. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Oracle.Modular
open Channel.Filtration Descent Many.Restart
open UniformNormalMenus
open scoped Classical

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] {F : Alphabet D}
  {G : Instance F} {K : Type} [Field K] [Fintype K] {b p : ℕ}
  {M J : Pauli.FiniteForm.Menu} {E : Set ℂ} {t : Physical.Input K D (ports G)}

def EvaluationModel.BookOrbit {k : Type} [Field k] [Algebra K k]
    {L : Finset ℂ} {E' : Set ℂ}
    (m : EvaluationModel (G := G) (Ω := k) (b := b) (M := M) (L := L) (E := E') t) : Prop :=
  Packed.lift (algebraMap K k) (Physical.pack (Many.ends G) t) =
    Packed.act m.gauge (Physical.pack (Many.ends G) m.output)

omit [Fintype K] in
theorem Normalizes.booked_evaluation_model
    (h : Normalizes (BookedNormal (b := b) (M := M) (J := J) (E := E) G) t p)
    (live : Physical.pack (Many.ends G) t ≠ 0) :
    ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (_ : CharP k p) (_ : Algebra K k)
      (m : EvaluationModel (G := G) (Ω := k) (b := b) (M := M) (L := bookPalette D b M J)
        (E := bookExclusions D b M J E) t),
        Nonempty (NormalBook m.model) ∧ m.BookOrbit := by
  obtain ⟨k,field,closed,char,j,w,⟨n,ordered,book⟩,u,c,hc,prod,input⟩ := h.local_frames live
  obtain ⟨P⟩ := n.exists_playback
  obtain ⟨a,ha,e⟩ := n.by_empiricalGauge
  let algebra := j.toAlgebra
  let m : EvaluationModel (G := G) (Ω := k) (b := b) (M := M) (L := bookPalette D b M J)
      (E := bookExclusions D b M J E) t :=
    ⟨w,n,ordered,P,u,fun v => c v * a v,fun v => mul_ne_zero (hc v) (ha v),by
      intro v
      funext x
      change j (t v x) = _
      rw [input,← Physical.at_action,e v,Local.action_smul,← Local.action_plain]
      simp only [Pi.smul_apply,smul_eq_mul,mul_assoc]⟩
  refine ⟨k,field,closed,char,algebra,m,book,?_⟩
  rw [EvaluationModel.BookOrbit,← Physical.pack_act]
  funext z
  change j (∏ v,t v (Physical.layout (Many.ends G) D z v)) =
    ∏ v,Many.Local.act (Many.ends G) u w v (Physical.layout (Many.ends G) D z v)
  rw [map_prod]
  simp only [input,Finset.prod_mul_distrib,prod,one_mul]

end Holant.Oracle.Modular
