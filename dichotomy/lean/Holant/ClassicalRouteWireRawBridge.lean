import Holant.ClassicalRouteRawPointSlot
import Holant.ClassicalRouteWireAlphabet

/-! The actual pure route transition has two reciprocal raw-slot
bridges, using the same physical bond and the same wire passage. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Pauli.Sites.Selection
open Matrix Channel Cook.Directed Conditional Change Oracle.Transfer Slot.Toral
open scoped Classical MatrixOrder ComplexOrder

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {W : N.Selection}
  {f : ∀ v,Config (Local I (fun _ => D) v) → ℂ}

theorem transition_wire_raw_bridges (hf : W.Flat f) (he : ∀ p,N.e p = Equiv.refl D)
    (v : V) (a : W.LabelsAt v) {c : ℂ} {i j : W.Positions v}
    (ready : Change.Ready (c • W.ketAt f v a)) (bond : ready.Bond i j)
    (pair : Change.Paired (c • W.ketAt f v a) i j)
    {y : W.Point} {L : Matrix (SpaceAt (W.point v a j)) (SpaceAt y) ℂ}
    (wire : W.Wire (W.point v a j) y L) :
    let A : Matrix (SpaceAt (W.point v a i)) (SpaceAt (W.point v a j)) ℂ := pair.W
    let M := A * L
    let left := W.rawPointSlot (W.point v a i)
    let right := W.rawPointSlot y
    W.transition f v i j a = ClassicalSum.Cycle.Transition.C
      (left.bridge right ((normFactor M)⁻¹ • M) Mᴴ)
      (right.bridge left Mᴴ ((normFactor M)⁻¹ • M)) := by
  let A : Matrix (SpaceAt (W.point v a i)) (SpaceAt (W.point v a j)) ℂ := pair.W
  let M := A * L
  have prop : Proportional A := hf.proportional a ready bond pair
  have unit : Proportional M := prop.mul (hf.passage wire.passage)
  dsimp only
  rw [W.transition_wire_pure hf he v a ready bond pair wire,
    W.embedded_adjoint_as_pointSlot_bridge M unit,W.embedded_as_pointSlot_bridge M,
    W.point_transition_raw]

theorem transition_wire_letter_bridges (hf : W.Flat f) (he : ∀ p,N.e p = Equiv.refl D)
    (v : V) (a : W.LabelsAt v) {c : ℂ} {i j : W.Positions v}
    (ready : Change.Ready (c • W.ketAt f v a)) (bond : ready.Bond i j)
    (pair : Change.Paired (c • W.ketAt f v a) i j)
    {y : W.Point} {L : Matrix (SpaceAt (W.point v a j)) (SpaceAt y) ℂ}
    (wire : W.Wire (W.point v a j) y L) :
    let left := W.rawPointSlot (W.point v a i)
    let right := (W.rawPointSlot y).retype wire.letterEquiv
    W.transition f v i j a = ClassicalSum.Cycle.Transition.C
      (left.bridge right ((normFactor pair.W)⁻¹ • pair.W) pair.Wᴴ)
      (right.bridge left pair.Wᴴ ((normFactor pair.W)⁻¹ • pair.W)) := by
  let A : Matrix (SpaceAt (W.point v a i)) (SpaceAt (W.point v a j)) ℂ := pair.W
  let M := A * L
  let left := W.rawPointSlot (W.point v a i)
  let right := W.rawPointSlot y
  let e := wire.letterEquiv
  have wireStar : Lᴴ = Lᵀ := by
    have h := congrArg Matrix.transpose wire.real_entries
    simpa using h
  have gram : M * Mᴴ = A * Aᴴ := by
    unfold M
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc L,wireStar,
      wire.mul_transpose.1,Matrix.one_mul]
  have norm : normFactor M = normFactor A := by rw [normFactor,normFactor,gram]
  have forward : M.submatrix id e = A := wire.mul_reindexed A
  have backward : Mᴴ.submatrix e id = Aᴴ := by
    rw [← Matrix.conjTranspose_submatrix,forward]
  have first := left.retype_bridge_right right e ((normFactor M)⁻¹ • M) Mᴴ
  have second := left.retype_bridge_left right e Mᴴ ((normFactor M)⁻¹ • M)
  have scaled : ((normFactor M)⁻¹ • M).submatrix id e = (normFactor A)⁻¹ • A := by
    ext x y
    change (normFactor M)⁻¹ * M.submatrix id e x y = (normFactor A)⁻¹ * A x y
    rw [forward,norm]
  rw [scaled,backward] at first second
  rw [W.transition_wire_raw_bridges hf he v a ready bond pair wire]
  exact congrArg₂ ClassicalSum.Cycle.Transition.C first.symm second.symm

end Holant.Pauli.Sites.Selection
