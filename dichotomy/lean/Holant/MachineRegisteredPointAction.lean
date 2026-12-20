import Holant.MachineRegisteredSharedLine
import Holant.ResidueRegisteredNormalizer

/-! Each direct line is a normalized outer product of the actual
physical action. The scalar depends only on the physical block,
independently of the chosen slot, its dimension or its packet. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace Holant.Pauli.Slot.Hilbert
open Matrix Channel
open scoped Classical MatrixOrder ComplexOrder

variable {X A B I : Type} [Fintype X] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype I] [AddCommGroup I]
  (U : Matrix X (A × B) ℂ) (T : Projective A I)

theorem packetLine_outer_trace (iso : Uᴴ * U = 1) (i : I) :
    packetLine U T i = (trace (U * Uᴴ))⁻¹ • Channel.outer (Slot.action U (T.U i)) := by
  rw [packetLine_formula,Matrix.trace_mul_comm,iso,Matrix.trace_one,Fintype.card_prod,
    Nat.cast_mul,packet_normalizer_eq]
  simp only [mul_inv]

end Holant.Pauli.Slot.Hilbert

namespace Holant.Pauli.Slot.Grid
open Matrix Channel
open scoped Classical ComplexOrder

variable {X J : Type} [Fintype X] {E : J → Op X}
  (U : Grid E) (a : J) (b : U.I)

theorem packetLine_outer_block {I : Type} [Fintype I] [AddCommGroup I]
    (T : Projective (U.T a b) I) (r : I) :
    Hilbert.packetLine (U.position b a) T r =
      (trace (E a))⁻¹ • Channel.outer (Slot.action (U.position b a) (T.U r)) := by
  rw [Hilbert.packetLine_outer_trace (U.position b a) T (U.position_iso b a),U.position_range]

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



private theorem outer_branches {A B : Type} {P : Prop} [Decidable P]
    {m : P → A} {n : ¬ P → A} {p : P → B} {q : ¬ P → B}
    (f : B → A) (yes : ∀ h,m h = f (p h)) (no : ∀ h,n h = f (q h)) :
    dite P m n = f (dite P p q) := by
  by_cases h : P
  · simp only [dite_eq_left h,yes]
  · simp only [dite_eq_right h,no]

open Data.TerminalLineAlphabet

def pointAction (x : X) (k : (S x).C × Fin d)
    (z₀ : LineName heads.P heads.pointCount x k) : Channel.Op D :=
  let j := Data.TerminalAlphabet.select heads.P ⟨x,k.1⟩ z₀.1
  let U := (terminalHead model ⟨x,k.1⟩).U
  let a := heads.selectedTag ⟨x,k.1⟩ z₀.1
  if h : heads.PointMarked ⟨x,k.1⟩ k.2 j then
    Slot.action (U.L.position h.choose_spec.choose a)
      ((heads.pointBasis x k.1 k.2 j h).T.U
        (Fin.cast (heads.pointCount_marked x k.1 k.2 j h) z₀.2))
  else U.E a

omit [∀ x,Fintype (J x)] in
theorem directLine_outer (x : X) (k : (S x).C × Fin d)
    (z₀ : LineName heads.P heads.pointCount x k) :
    heads.directLine x k z₀ =
      (trace ((terminalHead model ⟨x,k.1⟩).U.E (heads.selectedTag ⟨x,k.1⟩ z₀.1)))⁻¹ •
        Channel.outer (heads.pointAction x k z₀) := by
  let j := Data.TerminalAlphabet.select heads.P ⟨x,k.1⟩ z₀.1
  let a := heads.selectedTag ⟨x,k.1⟩ z₀.1
  let U := (terminalHead model ⟨x,k.1⟩).U
  simp only [directLine,pointAction]
  refine outer_branches (P := heads.PointMarked ⟨x,k.1⟩ k.2 j)
    (fun A : Channel.Op D => (trace (U.E a))⁻¹ • Channel.outer A) ?_ ?_
  · intro h
    exact U.L.packetLine_outer_block a h.choose_spec.choose (heads.pointBasis x k.1 k.2 j h).T
      (Fin.cast (heads.pointCount_marked x k.1 k.2 j h) z₀.2)
  · intro _
    exact Display.Code.matrixIdentity_formula U.panel.sectors a

end Holant.Oracle.Modular.TerminalProjectors
