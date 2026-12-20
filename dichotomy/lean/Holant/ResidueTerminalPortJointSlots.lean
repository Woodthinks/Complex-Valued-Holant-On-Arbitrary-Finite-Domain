import Holant.ResidueTerminalPortJointGauge
import Holant.MachineTerminalJointGaugeAction

/-! The same incidence gauge that changes the whole native ket also
conjugates each physical endpoint slot. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel Channel.Filtration Oracle.Chart Oracle.Chart.Transfer
  Oracle.Chart.JointFrame Oracle.Chart.Weyl Descent Many.Restart Pauli Pauli.Sites.Selection Change
open Channel.Filtration.Physical Channel.Filtration.Controlled Channel.Filtration.ReplayOp
open scoped Classical

private theorem identity_with_decision {A K : Type} [Field K] [d : DecidableEq A]
    {N : Matrix A A K} (h : N = 1) (e : DecidableEq A) : letI := e; N = 1 := by
  have eq : e = d := Subsingleton.elim _ _
  subst e
  exact h

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  {p : X → ℕ} [∀ x,CharP (Ω x) (p x)] [∀ x,CharP (J x) (p x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M) (L := L)
    (E := E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)
  (joint : Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst) heads.P heads.guardedSlot)
  (x : X)

local notation "W" => (model x).model.scan.Selection

omit [(x : X) → Fintype (J x)] in
theorem physical_port_joint_gauge_with_slots (v : Fin (G x).vertices) (a : (W).LabelsAt v)
    (i : ports (G x) v) (large : d ^ 2 < p x) :
    ∃ (c : Ω x) (H H' : ∀ t : ((W).item ⟨v,i⟩).L.I,
        Matrix (((W).item ⟨v,i⟩).L.T (a i) t) (((W).item ⟨v,i⟩).L.T (a i) t) (Ω x)),
      c ≠ 0 ∧ (∀ t,H t * H' t = 1) ∧ (∀ t,H' t * H t = 1) ∧
      heads.physicalPortSearchedV joint x v a i large * heads.physicalPortMaskU x v a i = c • kron H ∧
      heads.physicalPortMaskV x v a i * heads.physicalPortSearchedU joint x v a i large = c⁻¹ • kron H' ∧
      ∀ t (N : Matrix (((W).item ⟨v,i⟩).L.T (a i) t) (((W).item ⟨v,i⟩).L.T (a i) t) (Ω x)),
        heads.physicalPortSearchedV joint x v a i large *
          (heads.physicalPortMaskU x v a i * slotMatrix t N * heads.physicalPortMaskV x v a i) *
            heads.physicalPortSearchedU joint x v a i large = slotMatrix t (H t * N * H' t) := by
  obtain ⟨c,H,H',hc,hh,hh',forward,backward,_⟩ :=
    heads.physical_port_joint_gauge joint x v a i large
  refine ⟨c,H,H',hc,hh,hh',forward,backward,?_⟩
  intro t N
  rw [show heads.physicalPortSearchedV joint x v a i large *
      (heads.physicalPortMaskU x v a i * slotMatrix t N * heads.physicalPortMaskV x v a i) *
        heads.physicalPortSearchedU joint x v a i large =
      (heads.physicalPortSearchedV joint x v a i large * heads.physicalPortMaskU x v a i) *
        slotMatrix t N *
        (heads.physicalPortMaskV x v a i * heads.physicalPortSearchedU joint x v a i large) by
          simp only [Matrix.mul_assoc],forward,backward,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.smul_mul,smul_smul,inv_mul_cancel₀ hc,one_smul]
  exact kron_slot_conjugate H H'
    (fun j => identity_with_decision (hh j) (fun u v => Classical.propDecidable (u = v))) t N

end Holant.Oracle.Modular.TerminalProjectors
