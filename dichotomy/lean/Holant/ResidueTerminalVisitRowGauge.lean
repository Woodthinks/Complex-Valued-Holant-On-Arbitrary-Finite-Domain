import Holant.MachineRegisteredTrialCoordinates

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel Channel.Filtration Channel.Filtration.Physical
  Oracle.Chart Oracle.Chart.Transfer Oracle.Chart.JointFrame Oracle.Chart.Weyl Oracle.Tour Oracle.Book
  Descent Many.Restart Pauli Pauli.Sites.Selection Change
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

namespace VisitBranch
variable (t : Oracle.Sizes × (ℕ × ℕ × ℕ × ℕ)) (q : Input heads joint t)
local notation "request" => q.val.val.val
local notation "root" => (request).origin
local notation "v" => (((S root).formalIncidence (request).start).1)
local notation "W" => (model root).model.scan.Selection
local notation "B" => (model root).model.placement.viewed
local notation "pin" => (Many.ends (G root))

variable (a : ((model ((q.val.val.val).origin)).model.scan.Selection).LabelsAt ((((terminalData T G ρ e i₀ z) ((q.val.val.val).origin)).formalIncidence (q.val.val.val).start).1)) (labels : (heads.visitPhysicalRows (q.val.val.val) a).val = (q.val.val.val).labels)
  (large : (Fintype.card D) ^ 2 < p ((q.val.val.val).origin))

omit [(x : X) → Fintype (J x)] in
/-- A single family of reciprocal slot gauges simultaneously transports
all requested native coefficients, even on loop incidences. -/
theorem nativeKet_physical_product_gauge :
    ∃ (c : Ω root) (H H' : ∀ r : (W).Positions v,
      Matrix ((W).Row v a r) ((W).Row v a r) (Ω root)),
      c ≠ 0 ∧ (∀ r,H r * H' r = 1) ∧ (∀ r,H' r * H r = 1) ∧
      (fun z : Pauli.Change.Config ((W).Row v a) => θ root
        (nativeKet heads joint t q (physicalRowEquiv heads joint t q a labels large z))) =
      c • (Weyl.kron H *ᵥ (fun z => Descent.reduce (model root).model.place
        (model root).model.actualPrimal v ((B).word v a z))) ∧
      ∃ (localc : Holant.Oracle.Modular.ports (G root) v → Ω root)
        (X Z : ∀ i : Holant.Oracle.Modular.ports (G root) v,∀ t : ((W).item ⟨v,i⟩).L.I,
          Matrix (((W).item ⟨v,i⟩).L.T (a i) t) (((W).item ⟨v,i⟩).L.T (a i) t) (Ω root)),
        (∀ i,localc i ≠ 0) ∧ (∀ i t,X i t * Z i t = 1) ∧ (∀ i t,Z i t * X i t = 1) ∧
        (∀ i,heads.physicalPortSearchedV joint root v a i large * heads.physicalPortMaskU root v a i =
          localc i • Weyl.kron (X i)) ∧
        (∀ i,heads.physicalPortMaskV root v a i * heads.physicalPortSearchedU joint root v a i large =
          (localc i)⁻¹ • Weyl.kron (Z i)) ∧
        (∀ i s,stack (heads.physicalPortSearchedU joint root v a i large)
              (heads.physicalPortSearchedV joint root v a i large) *
              slotEmbedding (K := Ω root) (A := ((W).item ⟨v,i⟩).L.T (a i)) s =
            (stack (heads.physicalPortMaskU root v a i) (heads.physicalPortMaskV root v a i) *
              slotEmbedding (K := Ω root) (A := ((W).item ⟨v,i⟩).L.T (a i)) s) * stack (Z i s) (X i s) ∧
          slotReadback (K := Ω root) (A := ((W).item ⟨v,i⟩).L.T (a i)) s *
              stack (heads.physicalPortSearchedV joint root v a i large)
                (heads.physicalPortSearchedU joint root v a i large) =
            stack (X i s) (Z i s) *
              (slotReadback (K := Ω root) (A := ((W).item ⟨v,i⟩).L.T (a i)) s *
                stack (heads.physicalPortMaskV root v a i) (heads.physicalPortMaskU root v a i))) ∧
        (∀ i t,H ⟨i,t⟩ = if dual pin v i then (Z i t)ᵀ else X i t) ∧
        (∀ i t,H' ⟨i,t⟩ = if dual pin v i then (X i t)ᵀ else Z i t) := by
  simp only [nativeKet_physical_coordinates heads joint t q a labels large]
  exact heads.physical_row_product_gauge joint root v a large

end VisitBranch
end Holant.Oracle.Modular.TerminalProjectors
