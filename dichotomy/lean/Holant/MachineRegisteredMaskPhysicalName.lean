import Holant.MachineRegisteredMaskNumbering
import Holant.ResidueTerminalPortRouteFrames

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2500000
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

local notation "d" => Fintype.card D

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M) (L := L)
    (E := E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)
  (joint : Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst) heads.P heads.guardedSlot)
  (x : X)

local notation "W" => (model x).model.scan.Selection

open Holant.Oracle.Transfer
local notation "idx" => Pauli.Sites.Selection.matrixAlphabet D
local notation "Obj" => (fun (v : Fin (G x).vertices) (r : ports (G x) v) =>
  ((W).item ⟨v,r⟩).L)

omit [∀ x,Fintype (J x)] in
theorem named_from_physical_uv (v : Fin (G x).vertices) (a : (W).LabelsAt v)
    (r : ports (G x) v) (u : (Obj v r).I) (large : d ^ 2 < p x)
    {C : Type} [Fintype C] {R : Matrix (MatrixIndex D) (MatrixIndex D) (J x)}
    (side : Bool) (f : (Obj v r).T (a r) u ≃ C)
    {e : (Obj v r).T (a r) u ≃ C} (same : f = e) {S : SlotLift R C}
    (read :
      let A₀ := stack (heads.physicalPortSearchedU joint x v a r large)
        (heads.physicalPortSearchedV joint x v a r large) *
          slotEmbedding (K := Ω x) (A := (Obj v r).T (a r)) u
      let B₀ := slotReadback (K := Ω x) (A := (Obj v r).T (a r)) u *
        stack (heads.physicalPortSearchedV joint x v a r large) (heads.physicalPortSearchedU joint x v a r large)
      S.U.map (θ x).toRingHom = (if side then B₀ᵀ else A₀).submatrix idx (e.prodCongr e).symm ∧
      S.V.map (θ x).toRingHom = (if side then A₀ᵀ else B₀).submatrix (e.prodCongr e).symm idx) :
    SlotLift.NamedAt (heads.physicalPortSearchedRouteSlot joint x v a r u large)
      side f idx (θ x).toRingHom S :=
  SlotLift.NamedAt.of_read (heads.physicalPortSearchedRouteSlot joint x v a r u large)
    side f idx (θ x).toRingHom S same read

end Holant.Oracle.Modular.TerminalProjectors
