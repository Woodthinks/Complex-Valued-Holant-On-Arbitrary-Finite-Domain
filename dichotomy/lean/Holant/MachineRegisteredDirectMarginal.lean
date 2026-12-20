import Holant.MachineRegisteredDirectLine
import Holant.ClassicalTerminalIdentitySlot
import Holant.ClassicalGridCapacity

/-! The direct physical line index is nonempty and uniformly bounded.
Tracing either an actual packet line or a block identity gives a positive
multiple of the block, so any copy gate for these lines supplies the
exact read of the physical block label. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section

namespace Holant.Pauli.Display.Code
open Matrix Channel
open scoped Classical MatrixOrder ComplexOrder

variable {X I : Type} [Fintype X] [DecidableEq X] {E : I → Op X}

theorem matrixIdentity_formula (sectors : Conditional.Sectors E) (i : I) :
    matrixIdentity (E := E) i = (trace (E i))⁻¹ • Channel.outer (E i) := by
  have live := sectors.strict i
  let P := Channel.outer (E i)
  have idem : P * P = trace (E i) • P := by
    unfold P Channel.outer
    rw [Matrix.vecMulVec_mul_vecMulVec,Channel.pack_trace,sectors.adj,sectors.idem]
    ext a b
    simp [Matrix.vecMulVec_apply,mul_left_comm]
  apply Route.line_of_scaled_projection (pack (E i)) _ _ (inv_ne_zero live.ne') rfl
  · exact (Matrix.posSemidef_vecMulVec_self_star _).smul (inv_nonneg.mpr live.le)
  · change (trace (E i))⁻¹ • P * ((trace (E i))⁻¹ • P) = _
    rw [Matrix.smul_mul,Matrix.mul_smul,idem,inv_smul_smul₀ live.ne']
    rfl

theorem matrixIdentity_marginal (sectors : Conditional.Sectors E) (i : I) :
    Channel.left (matrixIdentity (E := E) i) = (trace (E i))⁻¹ • E i := by
  rw [matrixIdentity_formula sectors,Channel.left_smul,Channel.outer,Slot.Hilbert.left_outer,
    sectors.adj,sectors.idem]

end Holant.Pauli.Display.Code

namespace Holant.Pauli.Slot.Grid
open Matrix Channel
open scoped Classical ComplexOrder

variable {X J : Type} [Fintype X] {E : J → Op X}
  (U : Grid E) (a : J) (b : U.I)

theorem positive_packet_marginal {I : Type} [Fintype I] [AddCommGroup I]
    (T : Projective (U.T a b) I) (r : I) :
    ∃ c : ℂ,0 < c ∧ Channel.left (Hilbert.packetLine (U.position b a) T r) = c • E a := by
  have packet := Hilbert.packetLine_marginal (U.position b a) T (U.position_iso b a) r
  rw [U.position_range] at packet
  exact ⟨_,Hilbert.packet_normalizer_positive,packet⟩

end Holant.Pauli.Slot.Grid

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Many.Restart Pauli Pauli.Sites.Selection
open scoped Classical MatrixOrder ComplexOrder
attribute [local instance] ClassicalSum.tupleSort ClassicalSum.Family.tupleEq

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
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

omit [∀ x,Fintype (J x)] in
theorem pointCount_positive (x : X) (c : (S x).C) (s j : Fin d) :
    0 < heads.pointCount x c s j := by
  by_cases h : heads.PointMarked ⟨x,c⟩ s j
  · rw [heads.pointCount_marked x c s j h]
    let T := heads.pointBasis x c s j h
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) (0 : Fin T.n).isLt
  · rw [heads.pointCount_unmarked x c s j h]
    exact Nat.one_pos

omit [∀ x,Fintype (J x)] in
theorem pointCount_bound (x : X) (c : (S x).C) (s j : Fin d) :
    heads.pointCount x c s j ≤ d ^ 2 := by
  by_cases h : heads.PointMarked ⟨x,c⟩ s j
  · rw [heads.pointCount_marked x c s j h,(heads.pointBasis x c s j h).size]
    let p := heads.pointHead ⟨x,c⟩ s j h
    exact Nat.pow_le_pow_left
      (((model x).model.scan.Selection.item p.1).L.slot_le p.2.val.1 p.2.val.2) 2
  · rw [heads.pointCount_unmarked x c s j h]
    exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ Fintype.card_ne_zero)

omit [∀ x,Fintype (J x)] in
theorem directLine_marginal (x : X) (k : (S x).C × Fin d)
    (z₀ : Data.TerminalLineAlphabet.LineName heads.P heads.pointCount x k) :
    ∃ c : ℂ,0 < c ∧ Channel.left (heads.directLine x k z₀) =
      c • (terminalHead model ⟨x,k.1⟩).U.E (heads.selectedTag ⟨x,k.1⟩ z₀.1) := by
  let j := Data.TerminalAlphabet.select heads.P ⟨x,k.1⟩ z₀.1
  let a := heads.selectedTag ⟨x,k.1⟩ z₀.1
  let U := (terminalHead model ⟨x,k.1⟩).U
  simp only [directLine]
  by_cases h : heads.PointMarked ⟨x,k.1⟩ k.2 j
  · rw [dite_eq_left h]
    exact U.L.positive_packet_marginal a h.choose_spec.choose
      (heads.pointBasis x k.1 k.2 j h).T
      (Fin.cast (heads.pointCount_marked x k.1 k.2 j h) z₀.2)
  · rw [dite_eq_right h]
    exact ⟨_,inv_pos.mpr (U.panel.sectors.strict a),
      Display.Code.matrixIdentity_marginal U.panel.sectors a⟩

omit [∀ x,Fintype (J x)] in
theorem directLine_reads (x : X) (code : heads.DirectCodes x) (k : (S x).C × Fin d) :
    Display.Reads (model x).model.restart.pool
      (Pauli.Physical.matrices ((model x).model.restart.sites.position (headAt (Many.ends (G x)) k.1)))
      (heads.directLine x k)
      ((model x).model.restart.sites.position (headAt (Many.ends (G x)) k.1))
      ((terminalHead model ⟨x,k.1⟩).U.E ∘ heads.selectedTag ⟨x,k.1⟩) Sigma.fst := by
  choose weight positive marginal using heads.directLine_marginal x k
  exact Display.Code.reads_marginal (model x).model.restart.valid (code k)
    ((heads.physicalCatalog x).code k.1) Sigma.fst weight positive marginal

end Holant.Oracle.Modular.TerminalProjectors
