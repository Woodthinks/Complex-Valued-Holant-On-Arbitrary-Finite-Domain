import Holant.MachineTerminalJointAlignment

/-! A searched joint frame numbers its tensor-word coordinates through
the same sector carrier used by the actual input coefficient reader. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Oracle.Chart.JointFrame.Book
open Oracle Matrix
open scoped Classical

variable {D I X : Type} [Fintype D] [Nonempty D] [Fintype I] [DecidableEq I]
  {d : ℕ} {enc : X → Oracle.Word} {J : X → Type} [∀ x,Field (J x)] {e : Index J}
  {P : ∀ x,Matrix D D (J x)} {Q : ∀ x,I → Matrix (D × D) (D × D) (J x)}
  (B : Book d enc e P Q)

private def wordOrdinal (r : Fin (Fintype.card D + 1)) (t : Shape I d) (z : ShapeWord t) :
    Fin (Fintype.card D) :=
  if h : r.val = Fintype.card (ShapeWord t) then
    Fin.castLE (Nat.le_of_lt_succ r.isLt) (((enumerate r t h).symm z).1)
  else ⟨0,Fintype.card_pos⟩

/-- Within a fixed shape, the chart's word-to-carrier conversion is
computed from the known sector rank and the word itself. -/
def wordLetter (t : Shape I d) (x : B.At t) (z : ShapeWord t) : Fin (Fintype.card D) :=
  wordOrdinal (rank (P := P) x.val) t z

theorem wordLetter_eq (t : Shape I d) (x : B.At t) (z : ShapeWord t) :
    wordLetter B t x z =
      Fin.castLE (Nat.le_of_lt_succ (rank (P := P) x.val).isLt)
        (((B.letters x.val).symm
          (Equiv.cast (congrArg ShapeWord x.property.symm) z)).1) := by
  rcases x with ⟨x,hx⟩
  subst t
  unfold wordLetter wordOrdinal letters
  rw [dite_eq_left (B.dimension x)]
  rfl

theorem read_wordLetter (t : Shape I d) {Y : Type} {code : Y → Oracle.Word}
    (r : Y → B.At t) (z : Y → ShapeWord t)
    (hr : Computes code (fun y => enc (r y).val)) (hz : Tests code z) :
    Tape code (fun _ => Tape.number (n := Fintype.card D)) (fun y => B.wordLetter t (r y) (z y)) := by
  have ranks := B.knownRank.read (fun y => (r y).val) hr
  exact ((ranks.map₂ hz (fun rank z => wordOrdinal rank t z)).number Fin.val)

end Holant.Oracle.Chart.JointFrame.Book
