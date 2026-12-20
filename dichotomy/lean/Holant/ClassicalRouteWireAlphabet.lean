import Holant.ClassicalRouteFramedReverse
import Holant.MachineRouteSlotRetype

/-! A physical wire is a bijective relabelling of its two slot
alphabets, with matrix entries given by that same relabelling. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace Holant.Pauli.Sites.Selection
open Matrix Channel Cook.Directed
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {W : N.Selection}
  {x y : W.Point} {M : Matrix (SpaceAt x) (SpaceAt y) ℂ}

def Wire.letterEquiv (wire : W.Wire x y M) : SpaceAt x ≃ SpaceAt y where
  toFun i := (wire.peer_index i).choose
  invFun j := (wire.reverse.peer_index j).choose
  left_inv i := by
    have first := (wire.peer_index i).choose_spec
    have second := (wire.reverse.peer_index ((wire.peer_index i).choose)).choose_spec
    exact eq_of_heq (second.symm.trans first.symm)
  right_inv j := by
    have first := (wire.reverse.peer_index j).choose_spec
    have second := (wire.peer_index ((wire.reverse.peer_index j).choose)).choose_spec
    exact eq_of_heq (second.symm.trans first.symm)

theorem Wire.letterEquiv_heq (wire : W.Wire x y M) (i : SpaceAt x) :
    HEq i (wire.letterEquiv i) := (wire.peer_index i).choose_spec

theorem Wire.reindexed_matrix (wire : W.Wire x y M) :
    M.submatrix id wire.letterEquiv = 1 := by
  ext i j
  rw [Matrix.submatrix_apply,wire.delta]
  by_cases equal : i = j
  · subst j
    simp [wire.letterEquiv_heq]
  · have ne : ¬ HEq i (wire.letterEquiv j) := by
      intro h
      exact equal (eq_of_heq (h.trans (wire.letterEquiv_heq j).symm))
    simp [ne,equal]

theorem Wire.mul_reindexed (wire : W.Wire x y M)
    {Z : Type} [Fintype Z] (K : Matrix Z (SpaceAt x) ℂ) :
    (K * M).submatrix id wire.letterEquiv = K := by
  calc
    _ = K.submatrix (Equiv.refl _) (Equiv.refl _) *
        M.submatrix (Equiv.refl _) wire.letterEquiv :=
      (Matrix.submatrix_mul_equiv K M (Equiv.refl _) (Equiv.refl _) wire.letterEquiv).symm
    _ = K := by
      change K * M.submatrix id wire.letterEquiv = K
      rw [wire.reindexed_matrix,Matrix.mul_one]

end Holant.Pauli.Sites.Selection
