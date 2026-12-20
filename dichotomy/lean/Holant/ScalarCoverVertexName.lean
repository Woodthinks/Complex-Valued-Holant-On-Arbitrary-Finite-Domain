import Holant.ScalarCoverProbeRead
import Holant.MachineRegisteredAxisLabel

/-! The selected numerical packet is the line named by the physically
permuted head row. -/
set_option autoImplicit false
set_option maxHeartbeats 2700000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Tour Oracle.Book Many.Restart Pauli
open scoped Classical
attribute [local instance] ClassicalSum.tupleSort ClassicalSum.Family.tupleEq

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,DecidableEq (J x)] [∀ x,Algebra (K x) (J x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}
  {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M)
    (L := L) (E := E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D


open Data.TerminalLineAlphabet Oracle.Chart.Weyl Oracle.Chart.Transfer Pauli.Sites.Selection
local instance : NeZero d := ⟨Fintype.card_ne_zero⟩
variable (panel : heads.PointPanel) {w : ℕ} (bound : Fintype.card D ≤ w)
  (x : X) (pop : ∀ c,0 < (Data.TerminalAlphabet.labels heads.P ⟨x,c⟩).length)
  (q : heads.PointBlocks x) (u : heads.PointLines x) (k : (terminalData T G ρ e i₀ z x).C × Fin (Fintype.card D))

set_option quotPrecheck false
local notation "name₀" => (heads.pointNameEquiv x pop k (u k))
local notation "named₀" => (heads.pointNameEquiv x pop k
  (heads.permuteRow x pop (panel.line x) u k))
local notation "slot₀" => (⟨x,k.1⟩ : Data.HeadRequest S)
local notation "j₀" => (Data.TerminalAlphabet.select heads.P slot₀ (q k.1))
local notation "live₀" => (Data.TerminalAlphabet.select_live heads.P slot₀ (q k.1))
local notation "label₀" => (selectedPacketTotal (l:=d^2) heads.P heads.pointCount bound ⟨x,q⟩ k
  (u k) (heads.pointCount_positive x k.1 k.2 _))


omit [∀ x,Fintype (J x)] [∀ x,DecidableEq (J x)] in
theorem probeAt_holds (aligned : SameSector (l:=d^2) heads.P heads.pointCount bound ⟨x,q⟩ k (u k)) :
    heads.pointHolds slot₀ k.2 ⟨j₀,live₀⟩
      (heads.axisLabel x pop (heads.permuteRow x pop (panel.line x) u) k j₀)
      (heads.probeAt panel bound x q u k) := by
  have label : heads.axisLabel x pop (heads.permuteRow x pop (panel.line x) u) k j₀ =
      panel.line x k.1 k.2 j₀ label₀ := by
    have eq := heads.probeAt_name panel bound x pop q u k aligned
    have lab := congrArg (fun o : LineName heads.P heads.pointCount x k =>
      Data.TerminalAlphabet.select heads.P ⟨x,k.1⟩ o.1) eq
    rw [heads.axisLabel_eq x pop (heads.permuteRow x pop (panel.line x) u) k _ lab]
    exact Fin.ext (congrArg (fun o : LineName heads.P heads.pointCount x k => o.2.val) eq)
  rw [label]
  exact panel.holds slot₀ k.2 ⟨j₀,live₀⟩ label₀

end Holant.Oracle.Modular.TerminalProjectors
