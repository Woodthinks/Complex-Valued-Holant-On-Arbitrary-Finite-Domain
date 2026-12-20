import Holant.ScalarCoverProbeAction
import Holant.MachineRegisteredPointAction
import Holant.MachineRegisteredPointPermutation
import Holant.ScalarCoverPointPanel

/-! A numerical edge column on the selected packet. The line may be
permuted in each sector. The decoded ordinal is used by the reader
while the direct physical name is used by the correctness argument. -/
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

def probeAt : Relay.Label D (J x) :=
  panel.Q slot₀ k.2 ⟨j₀,live₀⟩ label₀

omit [∀ x,Fintype (J x)] [∀ x,DecidableEq (J x)] in
theorem probeAt_name (aligned : SameSector (l:=d^2) heads.P heads.pointCount bound ⟨x,q⟩ k (u k)) :
    (named₀) = ⟨q k.1,panel.line x k.1 k.2 j₀ label₀⟩ := by
  have range := (selectedPacketCode_range (l:=d^2) heads.P heads.pointCount bound ⟨x,q⟩ k
    (heads.pointCount_bound x k.1 k.2 _) (u k)).mp
      ((sameSector_iff (l:=d^2) heads.P heads.pointCount bound ⟨x,q⟩ k _).mp aligned)
  obtain ⟨r,eq⟩ := range
  have nm : (name₀) = ⟨q k.1,r⟩ := by
    rw [← eq]
    exact lineUnion_packet (l:=d^2) heads.P heads.pointCount bound ⟨x,q⟩ k
      (fun _ => heads.pointCount_bound x k.1 k.2 _) (heads.lineName_exists x pop k) r
  have idr : (label₀) = r := by
    rw [← eq]
    exact selectedPacketTotal_code heads.P heads.pointCount bound ⟨x,q⟩ k _ _ r
  unfold permuteRow
  rw [heads.pointPermutation_eq]
  dsimp only
  rw [nm,idr]

omit [∀ x,Fintype (J x)] [∀ x,DecidableEq (J x)] in
theorem probeAt_measure {p : ℕ} [CharP (Ω x) p] (large : d < p) (codes : heads.DirectCodes x)
    (aligned : SameSector (l:=d^2) heads.P heads.pointCount bound ⟨x,q⟩ k (u k)) (side : Bool) :
    let Q := probeFace side (heads.probeAt panel bound x q u k)
    Q ≠ 0 ∧ ∀ z : D × D,probeColumn Q z ≠ 0 →
      ProbeLift (model x).model.place (θ x).toRingHom (probeFrame side (terminalFrame model slot₀))
        (Many.Local.faceAction side (heads.pointAction x k named₀)) (probeColumn Q z) := by
  let a := heads.selectedTag slot₀ (named₀).1
  obtain ⟨w,hw⟩ := probe_trace_unit (ν:=(model x).model.place) large
    (terminalHead model slot₀).U.panel.sectors a
  have formula : heads.directLine x k (named₀) =
      (model x).model.place.A.subtype w.val • Channel.outer (heads.pointAction x k (named₀)) := by
    rw [hw]
    exact heads.directLine_outer x k _
  have idp := (codes k).sectors.idem (named₀)
  have nz := (codes k).sectors.live (named₀)
  rw [formula] at idp nz
  apply probe_measurement w (probeColumn_trace _ _ idp nz) _ side
  rw [← formula,heads.probeAt_name panel bound x pop q u k aligned]
  exact panel.holds slot₀ k.2 ⟨j₀,live₀⟩ label₀

end Holant.Oracle.Modular.TerminalProjectors
