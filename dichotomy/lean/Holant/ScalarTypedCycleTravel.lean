import Holant.ScalarTypedCycles
import Holant.ScalarCoverCycleTravel

/-! A typed walk is a closed return in the original slot network when
each of its arcs reads an actual pure leap in compatible coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Pauli.Sites.Selection
open Matrix Channel Cook.Directed Oracle.Tour
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {W : N.Selection}
  {f : ∀ v, Change.Config (Local I (fun _ => D) v) → ℂ}
  {n : ℕ} (π : Equiv.Perm (Fin n)) {X : Fin n → Type} [∀ j, Fintype (X j)]
  (dim : ∀ j, Fintype.card (X j) = Fintype.card (X (π j)))
  (p : Fin n → W.Point)
  (L : ∀ j, Matrix (X j) (SpaceAt (p j)) ℂ)
  (R : ∀ j, Matrix (SpaceAt (p j)) (X j) ℂ)
  (hL : ∀ j, L j * R j = 1) (hR : ∀ j, R j * L j = 1)
  (M : ∀ j, Matrix (X j) (X (π j)) ℂ)

include hL hR in
theorem typedWalk_period {e : ℕ} (hp : W.Period f e)
    (h0 : ∀ j, ¬ W.hit f (p j))
    (hM : ∀ j, ∃ (c : ℂ) (T : Matrix (SpaceAt (p j)) (SpaceAt (p (π j))) ℂ),
      W.Leap f (p j) (p (π j)) T ∧ M j = c • (L j * T * R (π j)))
    (i : Fin (count π)) :
    ∃ c : ℂ, (List.ofFn (typedWalk π dim M i).matrices).prod ^ e = c • 1 := by
  let j₀ (j : Fin (steps π i+1)) := Oracle.Tour.flatten π ⟨i,j⟩
  let L₀ (j : Fin (steps π i+1)) : Matrix (fibre (D:=X) π i) (SpaceAt (p (j₀ j))) ℂ :=
    (L (j₀ j)).submatrix (decode π dim i j) id
  let R₀ (j : Fin (steps π i+1)) : Matrix (SpaceAt (p (j₀ j))) (fibre (D:=X) π i) ℂ :=
    (R (j₀ j)).submatrix id (decode π dim i j)
  have hL₀ (j : Fin (steps π i+1)) : L₀ j * R₀ j = 1 := by
    change (L (j₀ j)).submatrix (decode π dim i j) (Equiv.refl _) *
      (R (j₀ j)).submatrix (Equiv.refl _) (decode π dim i j) = 1
    rw [Matrix.submatrix_mul_equiv,hL,Matrix.submatrix_one_equiv]
  have hR₀ (j : Fin (steps π i+1)) : R₀ j * L₀ j = 1 := by
    change (R (j₀ j)).submatrix (Equiv.refl _) (decode π dim i j) *
      (L (j₀ j)).submatrix (decode π dim i j) (Equiv.refl _) = 1
    rw [Matrix.submatrix_mul_equiv,hR,Matrix.submatrix_one_equiv]
  apply travel_cycle_power (fun j => p (j₀ j)) L₀ R₀ hL₀ hR₀ _ _ (h0 _) hp
  intro j
  have aux (a b c : Fin n) (eb : b = c) (u : fibre (D:=X) π i ≃ X a)
      (v : fibre (D:=X) π i ≃ X b) (N : Matrix (X a) (X c) ℂ)
      (h : ∃ (z : ℂ) (T : Matrix (SpaceAt (p a)) (SpaceAt (p c)) ℂ),
        W.Leap f (p a) (p c) T ∧ N = z • (L a * T * R c)) :
      ∃ (z : ℂ) (T : Matrix (SpaceAt (p a)) (SpaceAt (p b)) ℂ),
        W.Leap f (p a) (p b) T ∧
          N.submatrix u (v.trans (Equiv.cast (congrArg X eb))) =
            z • ((L a).submatrix u id * T * (R b).submatrix id v) := by
    subst c
    obtain ⟨z,T,hT,hz⟩ := h
    refine ⟨z,T,hT,?_⟩
    change N.submatrix u v = _
    rw [hz,Matrix.submatrix_smul]
    congr 1
  exact aux _ _ _ (next π i j) (decode π dim i j) (decode π dim i (finRotate _ j)) (M (j₀ j))
    (hM (j₀ j))

end Holant.Pauli.Sites.Selection
