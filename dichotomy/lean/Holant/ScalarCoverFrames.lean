import Holant.ScalarCoverRetention

/-! The physical wire cancels the transposed outgoing frame against its
paired incoming frame on the same cover axis carrier. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Matrix Channel Cook.Directed Change Slot.Array Many.Local
open Channel.Filtration.Physical (Input)
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D] [DecidableEq D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection}
  {A : W.Diagonal r} {F : W.Slots} {pin : (Σ v, I v) ≃ C × Bool}
  {P : Plan pin A F} (B : P.Viewed)
  {Ω : Type} [Fintype Ω] [DecidableEq Ω] {f : Input ℂ D I}
  (edge : C → Equiv.Perm Ω) (x : Ω → ∀ v, Occupied W f v)
  (h : ∀ q e, (B.branchNetwork f).label e true
    (x (edge e q) ((B.branchNetwork f).site e true)) =
      (B.branchNetwork f).label e false (x q ((B.branchNetwork f).site e false)))

omit [Fintype Ω] [DecidableEq Ω] in
theorem axisRead_heq (u : Ω × V) (i : W.Positions u.2)
    (z : W.Row u.2 (x u.1 u.2).val i) : HEq (B.axisRead edge x h u i z) z :=
  (cast_heq _ _).trans ((B.rename ⟨u.2,i.1⟩).on_cell _ i.2 z)

abbrev AxEnd := AxisWire (W:=W) (pin:=pin) (Ω:=Ω) × Bool

def endRead (s : AxEnd (W:=W) (pin:=pin) (Ω:=Ω)) :
    B.axisCarrier x s.1 ≃ SpaceAt (B.axisEndPoint edge x s) :=
  let p := (B.axisPin edge).symm s
  let hs := congrArg Prod.fst ((B.axisPin edge).apply_symm_apply s)
  (Equiv.cast (congrArg (B.axisCarrier x) hs.symm)).trans (B.axisRead edge x h p.1 p.2).symm

omit [Fintype Ω] [DecidableEq Ω] in
theorem endRead_heq (s : AxEnd (W:=W) (pin:=pin) (Ω:=Ω)) (z : B.axisCarrier x s.1) :
    HEq (B.endRead edge x h s z) z := by
  let p := (B.axisPin edge).symm s
  have he := (B.axisRead_heq edge x h p.1 p.2 (B.endRead edge x h s z)).symm
  rw [show B.axisRead edge x h p.1 p.2 (B.endRead edge x h s z) = _ from
    (B.axisRead edge x h p.1 p.2).apply_symm_apply _] at he
  exact he.trans (cast_heq _ _)

def endFrame (s : AxEnd (W:=W) (pin:=pin) (Ω:=Ω)) :
    Matrix (B.axisCarrier x s.1) (SpaceAt (B.axisEndPoint edge x s)) ℂ :=
  (chosen F (B.axisEndPoint edge x s)).val.submatrix (B.endRead edge x h s) id

omit [Fintype Ω] [DecidableEq Ω] in
theorem endFrame_iso (s : AxEnd (W:=W) (pin:=pin) (Ω:=Ω)) :
    let M := B.endFrame edge x h s
    M * Mᴴ = 1 ∧ Mᴴ * M = 1 := by
  let E := B.endRead edge x h s
  let U := chosen F (B.axisEndPoint edge x s)
  change U.val.submatrix E id * (U.val.submatrix E id)ᴴ = 1 ∧
    (U.val.submatrix E id)ᴴ * U.val.submatrix E id = 1
  rw [Matrix.conjTranspose_submatrix]
  let id₀ := Equiv.refl (SpaceAt (B.axisEndPoint edge x s))
  change U.val.submatrix E id₀ * U.valᴴ.submatrix id₀ E = 1 ∧
    U.valᴴ.submatrix id₀ E * U.val.submatrix E id₀ = 1
  rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,rot_right,rot_left]
  exact ⟨Matrix.submatrix_one_equiv E,Matrix.submatrix_one_equiv (Equiv.refl _)⟩

omit [Fintype Ω] [DecidableEq Ω] in
theorem endFrame_wire (e : AxisWire (W:=W) (pin:=pin) (Ω:=Ω)) (b : Bool)
    (ho : W.Opposite F)
    {M : Matrix (SpaceAt (B.axisEndPoint edge x (e,b))) (SpaceAt (B.axisEndPoint edge x (e,!b))) ℂ}
    (w : W.Wire (B.axisEndPoint edge x (e,b)) (B.axisEndPoint edge x (e,!b)) M) :
    M * (B.endFrame edge x h (e,!b))ᴴ = (B.endFrame edge x h (e,b))ᵀ := by
  ext i j
  let a := B.endRead edge x h (e,b) j
  let d := B.endRead edge x h (e,!b) j
  have he : HEq a d := (B.endRead_heq edge x h (e,b) j).trans
    (B.endRead_heq edge x h (e,!b) j).symm
  exact w.columns ho a d he i


omit [Fintype Ω] [DecidableEq Ω] in
theorem axisEndPoint_at (q : AxisEnds (W:=W) (Ω:=Ω)) :
    B.axisEndPoint edge x (B.axisPin edge q) = axisPoint x q :=
  congrArg (axisPoint x) ((B.axisPin edge).symm_apply_apply q)

omit [Fintype Ω] [DecidableEq Ω] in
theorem endFrame_pair_product (s : AxEnd (W:=W) (pin:=pin) (Ω:=Ω))
    (e : AxisWire (W:=W) (pin:=pin) (Ω:=Ω)) (b : Bool) (ho : W.Opposite F)
    (Q : Matrix (SpaceAt (B.axisEndPoint edge x s)) (SpaceAt (B.axisEndPoint edge x (e,b))) ℂ)
    {U : Matrix (SpaceAt (B.axisEndPoint edge x (e,b))) (SpaceAt (B.axisEndPoint edge x (e,!b))) ℂ}
    (w : W.Wire (B.axisEndPoint edge x (e,b)) (B.axisEndPoint edge x (e,!b)) U) :
    (B.endFrame edge x h s) * Q * (B.endFrame edge x h (e,b))ᵀ =
      (B.endFrame edge x h s) * (Q * U) * (B.endFrame edge x h (e,!b))ᴴ := by
  rw [Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc,B.endFrame_wire edge x h e b ho w]
end Holant.Pauli.Sites.Selection.Plan.Viewed
