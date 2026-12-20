import Holant.ResidueTerminalJointUnpad
import Holant.ResidueTerminalGaugePull
import Holant.ResidueTerminalPortCoordinates
import Holant.MachineTerminalPortRenameGauge
import Holant.MachineTerminalRenamedSlotGauge

/-! The geometric frame and searched frame at each actual incidence
are compared on the physical local slot word itself. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel Channel.Filtration Oracle.Chart Oracle.Chart.Transfer
  Oracle.Chart.JointFrame Oracle.Chart.Weyl Descent Many.Restart Pauli Pauli.Sites.Selection Change
open Channel.Filtration.Physical Channel.Filtration.Controlled Channel.Filtration.ReplayOp
open scoped Classical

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
local notation "B" => (model x).model.placement.viewed

def physicalPortMaskU (v : Fin (G x).vertices) (a : (W).LabelsAt v) (i : ports (G x) v) :
    Matrix D (Config (((W).item ⟨v,i⟩).L.T (a i))) (Ω x) := by
  let w := localHead (T := T) (ρ := ρ) (e := e) (i₀ := i₀) (z := z) (G := G) x v i
  let j := heads.localBlockEquiv x v i (a i)
  exact (((model x).gauge w.2).val *
    inc (Ω x) (PartialGrid.slot ((model x).model.placement.plan.loc w.2) (heads.tag w j))).submatrix id (heads.portWords x v i (a i))

def physicalPortMaskV (v : Fin (G x).vertices) (a : (W).LabelsAt v) (i : ports (G x) v) :
    Matrix (Config (((W).item ⟨v,i⟩).L.T (a i))) D (Ω x) := by
  let w := localHead (T := T) (ρ := ρ) (e := e) (i₀ := i₀) (z := z) (G := G) x v i
  let j := heads.localBlockEquiv x v i (a i)
  exact (((inc (Ω x) (PartialGrid.slot ((model x).model.placement.plan.loc w.2) (heads.tag w j)))ᵀ *
    ((model x).gauge w.2).inv).submatrix (heads.portWords x v i (a i)) id)

def physicalPortSearchedU (v : Fin (G x).vertices) (a : (W).LabelsAt v) (i : ports (G x) v)
    (large : d ^ 2 < p x) : Matrix D (Config (((W).item ⟨v,i⟩).L.T (a i))) (Ω x) := by
  let w := localHead (T := T) (ρ := ρ) (e := e) (i₀ := i₀) (z := z) (G := G) x v i
  let j := heads.localBlockEquiv x v i (a i)
  let state : Book.Active (fun w => heads.P w j.val) := ⟨w,j.property⟩
  exact (((joint.books j.val).U state).map (θ x).toRingHom).submatrix id
    (heads.physicalPortDigits joint x v a i large)

def physicalPortSearchedV (v : Fin (G x).vertices) (a : (W).LabelsAt v) (i : ports (G x) v)
    (large : d ^ 2 < p x) : Matrix (Config (((W).item ⟨v,i⟩).L.T (a i))) D (Ω x) := by
  let w := localHead (T := T) (ρ := ρ) (e := e) (i₀ := i₀) (z := z) (G := G) x v i
  let j := heads.localBlockEquiv x v i (a i)
  let state : Book.Active (fun w => heads.P w j.val) := ⟨w,j.property⟩
  exact (((joint.books j.val).V state).map (θ x).toRingHom).submatrix
    (heads.physicalPortDigits joint x v a i large) id

omit [(x : X) → Fintype (J x)] in
/-- The same local scalar and reciprocal matrices transport the ket
and all slot observables, at either endpoint of a wire. -/
theorem physical_port_joint_gauge (v : Fin (G x).vertices) (a : (W).LabelsAt v)
    (i : ports (G x) v) (large : d ^ 2 < p x) :
    ∃ (c : Ω x) (X Z : ∀ t : ((W).item ⟨v,i⟩).L.I,
        Matrix (((W).item ⟨v,i⟩).L.T (a i) t) (((W).item ⟨v,i⟩).L.T (a i) t) (Ω x)),
      c ≠ 0 ∧ (∀ t,X t * Z t = 1) ∧ (∀ t,Z t * X t = 1) ∧
      heads.physicalPortSearchedV joint x v a i large * heads.physicalPortMaskU x v a i = c • Oracle.Chart.Weyl.kron X ∧
      heads.physicalPortMaskV x v a i * heads.physicalPortSearchedU joint x v a i large = c⁻¹ • Oracle.Chart.Weyl.kron Z ∧
      (∀ t,
        stack (heads.physicalPortSearchedU joint x v a i large) (heads.physicalPortSearchedV joint x v a i large) *
            slotEmbedding (A := ((W).item ⟨v,i⟩).L.T (a i)) (K := Ω x) t =
          (stack (heads.physicalPortMaskU x v a i) (heads.physicalPortMaskV x v a i) * slotEmbedding (A := ((W).item ⟨v,i⟩).L.T (a i)) (K := Ω x) t) *
            stack (Z t) (X t) ∧
        slotReadback (A := ((W).item ⟨v,i⟩).L.T (a i)) (K := Ω x) t *
            stack (heads.physicalPortSearchedV joint x v a i large) (heads.physicalPortSearchedU joint x v a i large) =
          stack (X t) (Z t) *
            (slotReadback (A := ((W).item ⟨v,i⟩).L.T (a i)) (K := Ω x) t * stack (heads.physicalPortMaskV x v a i) (heads.physicalPortMaskU x v a i))) := by
  let w := localHead (T := T) (ρ := ρ) (e := e) (i₀ := i₀) (z := z) (G := G) x v i
  let j := heads.localBlockEquiv x v i (a i)
  let rename := (B).rename ⟨v,i⟩
  let number := heads.numberedSlots w
  let bound := heads.geometricSlot_le w j
  obtain ⟨c,X,Z,hc,xz,zx,forward,backward,_,slotEq,_,fitPhysical,fitSearched⟩ :=
    heads.physical_searched_joint_gauge joint w j large
  let state : Book.Active (fun u => heads.P u j.val) := ⟨w,j.property⟩
  let read := (Equiv.cast (congrArg ShapeWord (heads.selectedShape_eq_geometric joint w j large))).symm
  let U := inc (Ω x) (PartialGrid.slot ((model x).model.placement.plan.loc w.2) (heads.tag w j))
  have small : d < p x := by
    have h : 0 < d := Fintype.card_pos
    nlinarith
  have unit (t : Fin d) : (Fintype.card (Rest (ShapeLetter (heads.geometricShape w j)) t) : Ω x) ≠ 0 :=
    shape_unit (Ω x) small (heads.geometricShape w j) t
  have pos (t : (terminalHead model w).U.L.I) :
      0 < (heads.geometricShape w j (number t)).val := by
    change 0 < (heads.geometricShape w j (slotNumber (model := model) w t)).val
    rw [heads.geometricShape_at]
    exact Fintype.card_pos
  have absent (t : Fin d) (outside : ∀ k,number k ≠ t) :
      Subsingleton (ShapeLetter (heads.geometricShape w j) t) := by
    have shape := heads.geometricShape_absent w j t outside
    unfold ShapeLetter
    rw [shape]
    exact inferInstanceAs (Subsingleton (Fin 1))
  have unpadded := unpad_joint_gauge (I := (terminalHead model w).U.L.I) (J := ((W).item ⟨v,i⟩).L.I)
    (A := (terminalHead model w).U.L.T (heads.tag w j)) («B» := ((W).item ⟨v,i⟩).L.T (a i))
    (P := (heads.P w j.val).map (θ x).toRingHom)
    (Q := fun t => (heads.guardedSlot w j.val t).map (θ x).toRingHom)
    rename.axis (heads.portCell x v i (a i)) (heads.portWords x v i (a i))
    number bound read
    (((model x).gauge w.2).val * U) (Uᵀ * ((model x).gauge w.2).inv)
    (((joint.books j.val).U state).map (θ x).toRingHom)
    (((joint.books j.val).V state).map (θ x).toRingHom)
    (heads.portWords_reads x v i (a i)) fitPhysical fitSearched unit pos absent c X Z hc xz zx forward backward slotEq
  unfold ProductFrameRelation at unpadded
  obtain ⟨k,Y,G,hk,yg,gy,left,right,same⟩ := unpadded
  exact ⟨k,Y,G,hk,fun i => recode_inverse (yg i),fun i => recode_inverse (gy i),left,right,same⟩

end Holant.Oracle.Modular.TerminalProjectors
