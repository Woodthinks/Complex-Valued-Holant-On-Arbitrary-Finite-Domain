import Holant.MachineTerminalJointQuery
import Holant.MachineRouteJointSlotVisits

/-! The searched word basis and each route visit use the same two
matrices. The rank of a physical slot fixes the shape entry independently
of the chosen witness. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace Holant.Oracle.Chart.JointFrame
open Matrix Weyl
open scoped Classical Kronecker
variable {D I K : Type} [Fintype D] [Fintype I] [DecidableEq I] [Field K]
  {d p : ℕ} {s : Shape I d} {P : Matrix D D K} {Q : I → Matrix (D × D) (D × D) K}
  {U : Matrix D (ShapeWord s) K} {V : Matrix (ShapeWord s) D K}

abbrev RouteFits {A : I → Type} [∀ i, Fintype (A i)] (P : Matrix D D K)
    (Q : I → Matrix (D × D) (D × D) K) (Y : Matrix D (Word A) K)
    (Z : Matrix (Word A) D K) := Fits P Q canonicalSlot Y Z

omit [Fintype I] [DecidableEq I] in
theorem Fits.recode {A : Type} [Fintype A] {l r : DecidableEq A}
    {C : I → Matrix (A × A) (A × A) K} {U : Matrix D A K} {V : Matrix A D K}
    (h : @Fits D A I K _ _ _ l P Q C U V) : @Fits D A I K _ _ _ r P Q C U V := by
  cases Subsingleton.elim l r
  exact h

theorem Fits.routing (h : Fits P Q (shapeSlot s) U V) :
    RouteFits P (JointFrame.complete s P Q) U V := h.complete.recode

theorem shape_unit (K : Type) [Field K] [CharP K p] (large : d < p) (s : Shape I d) (i : I) :
    (Fintype.card (Rest (ShapeLetter s) i) : K) ≠ 0 := by
  unfold Rest
  rw [Fintype.card_pi,Nat.cast_prod]
  refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
  simp only [ShapeLetter,Fintype.card_fin]
  by_cases z : (s j.val).val = 0
  · simp [z]
  rw [max_eq_right (show 1 ≤ (s j.val).val by omega)]
  intro h
  have t := Nat.le_of_dvd (Nat.pos_of_ne_zero z) ((CharP.cast_eq_zero_iff K p _).mp h)
  have a := (s j.val).isLt
  omega

theorem Fits.slot_rank (h : Fits P Q (shapeSlot s) U V) (i : I)
    (unit : (Fintype.card (Rest (ShapeLetter s) i) : K) ≠ 0) :
    (Q i).rank = (s i).val ^ 2 := by
  by_cases a : (s i).val = 0
  · rw [h.slots i]
    simp [shapeSlot,a]
  have m := h.routing.routeSlot i unit
  have inv : m.V * m.U = 1 := by
    rw [m.inverse]
    ext
    simp [Matrix.one_apply]
  have eq := rank_of_paired_frame m.project inv
  simp only [JointFrame.complete,ite_eq_right a,Fintype.card_prod,ShapeLetter,Fintype.card_fin,
    max_eq_right (show 1 ≤ (s i).val by omega)] at eq
  exact eq.trans (sq _).symm

theorem Fits.shape_unique [CharP K p] (large : d < p) (h : Fits P Q (shapeSlot s) U V)
    {t : Shape I d} {Y : Matrix D (ShapeWord t) K} {Z : Matrix (ShapeWord t) D K}
    (g : Fits P Q (shapeSlot t) Y Z) : s = t := by
  funext i
  apply Fin.ext
  have eq := (h.slot_rank i (shape_unit K large s i)).symm.trans
    (g.slot_rank i (shape_unit K large t i))
  nlinarith

namespace Book
variable {X : Type} {enc : X → Oracle.Word} {J : X → Type} [∀ x,Field (J x)]
  {e : Index J} {P₀ : ∀ x,Matrix D D (J x)} {Q₀ : ∀ x,I → Matrix (D × D) (D × D) (J x)}
  (B : Book d enc e P₀ Q₀) (t : Shape I d)

abbrev At := {x // B.shape x = t}

def u (y : B.At t) := (B.U y.val).submatrix id (Equiv.cast (congrArg ShapeWord y.property.symm))
def v (y : B.At t) := (B.V y.val).submatrix (Equiv.cast (congrArg ShapeWord y.property.symm)) id

theorem joint (y : B.At t) :
    RouteFits (P₀ y.val) (complete t (P₀ y.val) (Q₀ y.val)) (B.u t y) (B.v t y) := by
  rcases y with ⟨x,hx⟩
  subst t
  exact (B.fit x).routing

theorem route (ops : e.RingOps false (fun _ => True) enc)
    (i : I) (unit : ∀ y : B.At t,(Fintype.card (Rest (ShapeLetter t) i) : J y.val) ≠ 0) :
    MatRead (fun y : B.At t => enc y.val) (e.pull Subtype.val)
      (fun y => ((B.joint t y).routeSlot i (unit y)).U) ∧
    MatRead (fun y : B.At t => enc y.val) (e.pull Subtype.val)
      (fun y => ((B.joint t y).routeSlot i (unit y)).V) :=
  Fits.routeSlot_read (B.joint t) (ops.read Subtype.val (.identity _)) (B.left t) (B.right t) i unit

end Book
end Holant.Oracle.Chart.JointFrame
