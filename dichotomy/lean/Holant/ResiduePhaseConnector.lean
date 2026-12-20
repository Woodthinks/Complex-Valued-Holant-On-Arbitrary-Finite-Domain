import Holant.ClassicalRouteRawPointSlot
import Holant.MachineRouteSlotOrientation
import Holant.ClassicalLiftVisit

/-! A physical visit ends in the dual matrix space. The transpose on
the second slot supplies exactly that dual, before changing its frame. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Transfer.SlotLift
open Matrix ClassicalSum.Cycle.Transition
open scoped Classical

theorem transition_scaled_transpose {X A B K : Type} [Fintype X] [DecidableEq X]
    [Fintype A] [Fintype B] [Field K] {P Q : Matrix X X K}
    (s : SlotLift P A) (t : SlotLift Q B)
    (a b : K) (ha : a ≠ 0) (hb : b ≠ 0)
    (M : Matrix A B K) (N : Matrix B A K) :
    C ((s.rescale a ha).bridge (t.rescale b hb).transpose M N)
      ((t.rescale b hb).transpose.bridge (s.rescale a ha) N M) =
      C (s.bridge t.transpose M N) (t.transpose.bridge s N M) := by
  have eq : (t.rescale b hb).transpose = t.transpose.rescale b⁻¹ (inv_ne_zero hb) := by
    cases t
    simp only [transpose,rescale,inv_inv,Matrix.transpose_smul]
  rw [eq]
  exact s.transition_rescale t.transpose a b⁻¹ ha (inv_ne_zero hb) M N

end Holant.Oracle.Transfer.SlotLift

namespace Holant.Pauli.Sites.Selection
open Matrix Channel Cook.Directed Oracle.Transfer Oracle.Chart.Transfer Slot.Toral Slot.Hilbert
open ClassicalSum.Cycle.Transition
open scoped Classical MatrixOrder ComplexOrder

variable {α D V : Type} [Fintype α] [DecidableEq α] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle α} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {W : N.Selection}

abbrev bondBack {A B : Type} [Fintype A] [Fintype B] (M : Matrix A B ℂ) :=
  (normFactor M)⁻¹ • Mᴴ

theorem bondBack_inverse {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [DecidableEq A] [DecidableEq B] (M : Matrix A B ℂ)
    (hm : Proportional M) : bondBack M * M = 1 := by
  rw [bondBack,Matrix.smul_mul,hm.factor.2.2,smul_smul,inv_mul_cancel₀ hm.factor.1.ne',one_smul]

theorem bond_between {A B : Type} [Fintype A] [Fintype B] (M : Matrix A B ℂ) :
    between M (bondBack M) = adjointAction M := by
  rw [← adjointAction_between]
  ext ⟨a,b⟩ ⟨c,d⟩
  simp [between,bondBack]
  ring

theorem bond_between_back {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (M : Matrix A B ℂ) (hm : Proportional M) :
    between (bondBack M) M = (adjointAction M)ᴴ := by
  have real : star (normFactor M) = normFactor M :=
    (IsSelfAdjoint.of_nonneg hm.factor.1.le).star_eq
  rw [← bond_between]
  ext ⟨a,b⟩ ⟨c,d⟩
  simp [between,bondBack,Matrix.conjTranspose_apply,real]
  ring

theorem physical_connector_pair {f : ∀ v,Change.Config (Local I (fun _ => D) v) → ℂ}
    (flat : W.Flat f) {v : V} {a : W.LabelsAt v} {i j : W.Positions v} {c : ℂ}
    (ready : Change.Ready (c • W.ketAt f v a)) (bond : ready.Bond i j)
    (Q : Change.Paired (c • W.ketAt f v a) i j) (r s : ℂ) (hr : r ≠ 0) (hs : s ≠ 0) :
    let p := (W.rawPointSlot (W.point v a i)).rescale r hr
    let q := ((W.rawPointSlot (W.point v a j)).rescale s hs).transpose
    W.transition f v i j a = C (p.bridge q Q.W (bondBack Q.W)) (q.bridge p (bondBack Q.W) Q.W) := by
  dsimp only
  refine Eq.trans ?_ ((W.rawPointSlot (W.point v a i)).transition_scaled_transpose
    (W.rawPointSlot (W.point v a j)) r s hr hs Q.W (bondBack Q.W)).symm
  let x := W.point v a i
  let y := W.point v a j
  refine Eq.trans ?_ ((W.pointSlot x).transition_scaled_transpose (W.pointSlot y)
    (W.pointFactor x)⁻¹ (W.pointFactor y)⁻¹ (inv_ne_zero (W.pointFactor_ne x))
    (inv_ne_zero (W.pointFactor_ne y)) Q.W (bondBack Q.W)).symm
  rw [transition_pure i j a flat ready bond Q]
  unfold SlotLift.bridge
  erw [bond_between Q.W,
    bond_between_back Q.W (flat.proportional a ready bond Q)]
  unfold connector Slot.Array.flow Slot.Hilbert.bridge
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,← Matrix.mul_assoc]
  rfl

end Holant.Pauli.Sites.Selection
