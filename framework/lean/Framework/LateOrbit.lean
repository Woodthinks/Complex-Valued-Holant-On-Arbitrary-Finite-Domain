import Framework.ClosedOrbit
import Framework.Prescribed

/-! The lower table construction, with the orbit assertions in both the polynomial and ordinary complex topologies. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Late
open Interpolation

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]

def Closed (F : Alphabet D) := hull (Frames.orbit F)=Frames.orbit F ∧ IsClosed (Frames.orbit F)

theorem Pair.closed {F G : Alphabet D} {n : ℕ} (h : Pair F G n) : Closed F ∧ Closed G :=
  ⟨⟨Frames.full_span h.full_left,Frames.closed h.full_left⟩,
   ⟨Frames.full_span h.full_right,Frames.closed h.full_right⟩⟩

theorem complete (k : 3 ≤ Fintype.card D) {n : ℕ} (s : 4 ≤ n) (e : Even n) :
    ∃ F G : Alphabet D, Pair F G n ∧ Closed F ∧ Closed G := by
  obtain ⟨F,G,h⟩ := prescribed k s e
  exact ⟨F,G,h,h.closed⟩

end Holant.Framework.Late
