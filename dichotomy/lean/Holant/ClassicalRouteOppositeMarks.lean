import Holant.ClassicalRouteOppositeSlots
import Holant.ClassicalToralFits

/-! Opposite physical slot frames are adapted to the toral marks on
one incidence exactly when they are adapted on the other incidence. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace Holant.Pauli.Sites.Profile

open Matrix Holant.Channel Holant.Cook.Directed Gauge Slot.Toral
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {p : Σ v,I v} {P : N.Profile p}

theorem Diagonal.mark_eq_space (A : P.Diagonal r) (a : P.Point) (i j : P.Fiber a) :
    A.mark a.1 a.2 i = A.mark a.1 a.2 j ↔ ∀ z ∈ A.space a, z i = z j := by
  rw [A.mark_iff]
  constructor
  · rintro h _ ⟨z,hz,rfl⟩
    exact h z hz
  exact fun h z hz => h _ ⟨z,hz,rfl⟩

abbrev Diagonal.adapted (A : P.Diagonal r) (F : P.Frames) (a : P.Point) :=
  ∀ i j, ((A.columns a).valᴴ * (F a.1 a.2).valᴴ) i j ≠ 0 →
    A.mark a.1 a.2 i = A.mark a.1 a.2 j

theorem mirror_adapted {t : N.Sources} {P : N.Profile t.val} {Q : N.Profile (N.σ t.val)}
    (e : Q = P.reverse (t := t)) {A : P.Diagonal r} {E : Q.Diagonal r} (he : HEq E (A.reverse (t := t)))
    {F : P.Frames} {L : Q.Frames} (hl : HEq L (fun j i => FiniteForm.opposite (F j i))) (a : P.Point) :
    A.adapted F a ↔ E.adapted L (flip t e a) := by
  subst Q
  obtain rfl := eq_of_heq he
  obtain rfl := eq_of_heq hl
  change (∀ i j, ((A.columns a).valᴴ * (F a.1 a.2).valᴴ) i j ≠ 0 → A.mark a.1 a.2 i = A.mark a.1 a.2 j) ↔
    ∀ i j, ((FiniteForm.opposite (A.columns a)).valᴴ * (FiniteForm.opposite (F a.1 a.2)).valᴴ) i j ≠ 0 →
      (A.reverse (t := t)).mark a.1 a.2 i = (A.reverse (t := t)).mark a.1 a.2 j
  have eq : (FiniteForm.opposite (A.columns a)).valᴴ * (FiniteForm.opposite (F a.1 a.2)).valᴴ =
      ((A.columns a).valᴴ * (F a.1 a.2).valᴴ)ᴴᵀ := by
    change ((A.columns a).valᴴᵀ)ᴴ * ((F a.1 a.2).valᴴᵀ)ᴴ = _
    simp only [Matrix.conjTranspose_transpose_eq_transpose_conjTranspose,Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_mul,Matrix.transpose_mul]
  rw [eq]
  have hmark (i j : P.Fiber a) : (A.reverse (t := t)).mark a.1 a.2 i = (A.reverse (t := t)).mark a.1 a.2 j ↔
      A.mark a.1 a.2 i = A.mark a.1 a.2 j := by
    rw [(A.reverse (t := t)).mark_eq_space a i j,A.mark_eq_space a i j,reverse_space]
    exact Iff.rfl
  simp only [Matrix.transpose_apply,Matrix.conjTranspose_apply,star_ne_zero,hmark]

end Holant.Pauli.Sites.Profile

namespace Holant.Pauli.Sites.Selection

open Matrix Holant.Channel Holant.Cook.Directed Gauge
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection} {A : W.Diagonal r} {F : W.Slots}
  {x y : W.Point} {M : Matrix (SpaceAt x) (SpaceAt y) ℂ}

omit [DecidableEq D] in
theorem Wire.adapted (g : W.Wire x y M) (ha : W.Dual r A) (ho : W.Opposite F) :
    (A x.1).adapted (F x.1) x.2 ↔ (A y.1).adapted (F y.1) y.2 := by
  cases g with
  | forward t a => exact Profile.mirror_adapted (W.dual t) (ha t) (ho t) a
  | backward t a => exact (Profile.mirror_adapted (W.dual t) (ha t) (ho t) a).symm

omit [DecidableEq D] in
theorem Wire.witnessed (g : W.Wire x y M) : W.witnessed x ↔ W.witnessed y := by
  cases g with
  | forward t a => exact (Profile.flip_mark t (W.dual t) a).symm
  | backward t a => exact Profile.flip_mark t (W.dual t) a

end Holant.Pauli.Sites.Selection
