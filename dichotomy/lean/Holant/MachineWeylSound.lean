import Holant.MachineWeylTest
import Holant.MachinePaired

/-!
# Independence of the chosen Pauli table

The conclusion needed by the quadratic solver follows for every
accepted coordinate chart. A line test on the physical ket and its
dual is invariant under changing a representative, changing the
coordinates and inserting inactive zero labels.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart.Weyl
open Matrix Quadratic

variable {D I G B k : Type} [Field k] [Fintype D]
  {Q : I → Matrix (D × D) (D × D) k}
  {x y : D → k}

def Sound (Q : I → Matrix (D × D) (D × D) k) (x y : D → k) :=
  ∀ i (M : Matrix D D k), Q i *ᵥ flat M = flat M → Follows x y M

theorem from_lines {T : Type} (L : T → Matrix D D k)
    (h : ∀ t, Follows x y (L t))
    (q : ∀ i (M : Matrix D D k), Q i *ᵥ flat M = flat M →
      M = 0 ∨ ∃ t, ∃ c : k, M = c • L t) : Sound Q x y := by
  intro i M hi
  rcases q i M hi with rfl | ⟨t,c,rfl⟩
  · simp [Follows]
  · exact (h t).scaled c

variable [Fintype G] [AddCommGroup G] [AddCommGroup B] [DecidableEq G] [DecidableEq D]
  {P : Characters G B k} {U : Matrix D G k} {V : Matrix G D k}

theorem Coordinates.transported (h : Coordinates Q U V P) (s : Sound Q x y) :
    P.Eigenlines (V *ᵥ x) (y ᵥ* U) := by
  apply (P.follows _ _).mpr
  intro a b
  obtain ⟨i,hi⟩ := h.line a b
  exact Follows.chart U V h.inverse x y (s i _ hi)

theorem Coordinates.pairing [Fintype B] (h : Coordinates Q U V P) (s : Sound Q x y)
    (he : y ⬝ᵥ x = 1) (hb : (Fintype.card B : k) ≠ 0) :
    let v := V *ᵥ x
    let w := y ᵥ* U
    (∑ g, w g * v g) = 1 ∧ P.Eigenlines v w ∧ Paired v w := by
  have e : (y ᵥ* U) ⬝ᵥ (V *ᵥ x) = 1 := by
    rw [← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,h.forward,Matrix.one_mulVec,he]
  have z := h.transported s
  exact ⟨e,z,z.paired e hb⟩

end Holant.Oracle.Chart.Weyl
