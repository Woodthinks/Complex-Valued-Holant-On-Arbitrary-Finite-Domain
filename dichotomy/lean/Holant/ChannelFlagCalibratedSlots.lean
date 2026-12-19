import Holant.ChannelFlagBooksSelect

/-! Pauli calibration and a toral basis can be imposed simultaneously.
Registered slots have constant toral mark, so calibration is unrestricted
there. Elsewhere the adjoint of the toral basis retains the marks. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Gauge Cook.Directed
open scoped Classical

namespace FiniteForm

theorem opposite_inv {X : Type} [Fintype X] [DecidableEq X] (U : Rot X) :
    (opposite U)⁻¹ = opposite U⁻¹ := by
  apply Subtype.ext
  change (U.valᴴᵀ)ᴴ = (U.valᴴ)ᴴᵀ
  exact Matrix.conjTranspose_transpose_eq_transpose_conjTranspose _

end FiniteForm

namespace Sites.Profile

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ u, Fintype (I u)] [∀ u, DecidableEq (I u)]
  {N : Sites S I (fun _ => D)} {r : N.Toral}
  {M : FiniteForm.Menu} {p : Σ u, I u} {t : N.Sources}
  {L : N.Profile p} (A : L.Diagonal r) (K : L.Charts M)

def calibratedFrames : L.Frames := fun j i =>
  if h : L.Marked j i then K.U j i h else (A.F j i)⁻¹

omit [DecidableEq D] in
theorem calibratedFrames_marked (j : L.J) (i : L.L.I) (h : L.Marked j i) :
    L.calibratedFrames A K j i = K.U j i h := dite_eq_left h

theorem calibratedFrames_reads (H : Physical S) (j : L.J) :
    A.Admissible j (L.calibratedFrames A K j) := by
  intro i x y he
  by_cases h : L.Marked j i
  · exact A.constant_mark j i H h x y
  have e : L.calibratedFrames A K j i = (A.F j i)⁻¹ := dite_eq_right h
  rw [e] at he
  change ((A.F j i).valᴴ * (A.F j i).valᴴᴴ) x y ≠ 0 at he
  rw [Matrix.conjTranspose_conjTranspose,rot_left] at he
  exact congrArg (A.mark j i) (by simpa [Matrix.one_apply] using he)

omit [DecidableEq D] in
theorem calibratedFrames_reverse {U : N.Profile t.val} (A : U.Diagonal r) (K : U.Charts M) :
    (U.reverse (t := t)).calibratedFrames (A.reverse (t := t)) (K.reverse (t := t)) =
      fun j i => FiniteForm.opposite (U.calibratedFrames A K j i) := by
  funext j i
  unfold calibratedFrames
  by_cases h : U.Marked j i
  · rw [dite_eq_left h, dite_eq_left ((U.mirror_mark (t := t) j i).mpr h)]
    rfl
  rw [dite_eq_right h, dite_eq_right (mt ((U.mirror_mark (t := t) j i).mp) h)]
  exact @FiniteForm.opposite_inv _ (U.L.dim j i) (U.L.eq j i) (A.F j i)

omit [DecidableEq D] in
theorem calibratedFrames_dual {U : N.Profile t.val} {L : N.Profile (N.σ t.val)}
    (e : L = U.reverse (t := t)) {A : U.Diagonal r} {A' : L.Diagonal r}
    {K : U.Charts M} {K' : L.Charts M} (hA : HEq A' (A.reverse (t := t)))
    (hK : HEq K' (K.reverse (t := t))) :
    HEq (L.calibratedFrames A' K') (fun (j : U.J) (i : U.L.I) =>
      FiniteForm.opposite (U.calibratedFrames A K j i)) := by
  subst L
  cases hA
  cases hK
  exact (calibratedFrames_reverse A K).heq

end Sites.Profile

namespace Sites.Selection

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ u, Fintype (I u)] [∀ u, DecidableEq (I u)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection}
  {M : FiniteForm.Menu} (A : W.Diagonal r) (K : W.Charts M)

def calibratedSlots : W.Slots := fun p => (W.item p).calibratedFrames (A p) (K p)

theorem calibratedSlots_reads (H : Physical S) : W.Reads A (calibratedSlots A K) :=
  fun p j => Sites.Profile.calibratedFrames_reads (A p) (K p) H j

omit [DecidableEq D] in
theorem calibratedSlots_opposite (hA : W.Dual r A) (hK : W.Coherent K) :
    W.Opposite (calibratedSlots A K) := fun t =>
  Sites.Profile.calibratedFrames_dual (W.dual t) (hA t) (hK t)

omit [DecidableEq D] in
theorem calibratedSlots_marked (x : W.Point) (h : W.witnessed x) :
    chosen (calibratedSlots A K) x = (K x.1).U x.2.1 x.2.2 h :=
  Sites.Profile.calibratedFrames_marked (A x.1) (K x.1) x.2.1 x.2.2 h

end Sites.Selection
end Holant.Pauli
