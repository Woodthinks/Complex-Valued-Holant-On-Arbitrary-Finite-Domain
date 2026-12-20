import Holant.MachineTerminalGeometricRank
import Holant.ResidueTerminalRouteGuard

/-! The common terminal sector has precisely the product dimension of
the physical grid, before any joint numerical frame is selected. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel Channel.Filtration Oracle.Chart Oracle.Chart.Transfer
  Many.Restart Pauli Descent
open Channel.Filtration.ReplayOp
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  {p : X → ℕ} [∀ x,CharP (Ω x) (p x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "Head" => Data.HeadRequest S

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M) (L := L)
    (E := E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)

omit [(x : X) → Fintype (J x)] in
theorem sector_rank_product (w : Head) (j : Cut.Used (heads.P w))
    (large : Fintype.card D < p w.1) :
    ((heads.P w j.val).map (θ w.1).toRingHom).rank =
      ∏ i : (terminalHead model w).U.L.I,
        Fintype.card ((terminalHead model w).U.L.T (heads.tag w j) i) := by
  let H := terminalHead model w
  let frame := terminalFrame model w
  let tag := heads.tag w j
  let g := frame.source.g
  have originalIdem : H.U.E tag * H.U.E tag = H.U.E tag := H.U.panel.sectors.idem tag
  have sourceIdem : Controlled.conj g (H.U.E tag) * Controlled.conj g (H.U.E tag) =
      Controlled.conj g (H.U.E tag) := by
    rw [← Controlled.conj_mul,originalIdem]
  obtain ⟨B,along,eq⟩ := heads.scalar w j
  have residueRank := along.rank_eq sourceIdem large
  have sourceRank : (Controlled.conj g (H.U.E tag)).rank = (H.U.E tag).rank :=
    rank_paired_conjugate (H.U.E tag) g.val g.inv g.val_inv g.inv_val
  have geomRank : (H.U.E tag).rank = Fintype.card (Pauli.Change.Config (H.U.L.T tag)) :=
    rank_of_paired_frame (H.U.L.supp tag) (H.U.L.iso tag)
  calc
    ((heads.P w j.val).map (θ w.1).toRingHom).rank = (frame.numeric.push B).rank := by rw [eq]
    _ = B.rank := frame.numeric.push_rank B
    _ = (Controlled.conj g (H.U.E tag)).rank := residueRank
    _ = (H.U.E tag).rank := sourceRank
    _ = Fintype.card (Pauli.Change.Config (H.U.L.T tag)) := geomRank
    _ = ∏ i : H.U.L.I,Fintype.card (H.U.L.T tag i) := by simp [Pauli.Change.Config,Fintype.card_pi]

end Holant.Oracle.Modular.TerminalProjectors
