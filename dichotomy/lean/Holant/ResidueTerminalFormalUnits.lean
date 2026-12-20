import Holant.ResidueTerminalPointSpin
import Holant.ResidueTerminalLocalUnit

/-! Choose one normalized native unit for each formal slot and each
of its sectors, independently of the visited row. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace Holant.Oracle.Modular.UniformNormalMenus.NormalBook
open Matrix Channel Pauli Cook.Directed Descent Channel.Filtration Many.Restart
  Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed Change Slot.Array
open Channel.Filtration.ReplayOp
open scoped Classical

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {G : Instance F} {k : Type} [Field k] {b : ℕ}
  {M J : FiniteForm.Menu} {E : Set ℂ} {y : Physical.Input k D (ports G)}
  {n : EmpiricalScan.NormalModel (Many.ends G) b M (bookPalette D b M J)
    (bookExclusions D b M J E) y}
  (book : NormalBook n)
local notation "W" => n.scan.Selection
local notation "f" => n.scan.r.updated n.scan.adjusted book.original

/-- A sector may be absent from all occupied rows. In that case its
formal native unit is the identity. -/
def formalSectorNativeUnit (q : (W).Formal) (j : (W).J q.1) :
    ((W).item q.1).L.T j q.2 → n.place.Aˣ := by
  classical
  by_cases present : ∃ a : Occupied W f q.1.1,a.val q.1.2 = j
  · let a := Classical.choose present
    let eq := Classical.choose_spec present
    let pos : (W).Positions q.1.1 := ⟨q.1.2,q.2⟩
    let letter : (W).Row q.1.1 a.val pos ≃ ((W).item q.1).L.T j q.2 :=
      Equiv.cast (congrArg (fun z => ((W).item q.1).L.T z q.2) eq)
    let ref : ((W).item q.1).L.T j q.2 := Classical.arbitrary _
    let selected := book.native_point_normalized_units q.1.1 a pos (letter.symm ref)
    exact fun x => (Classical.choose selected) (letter.symm x)
  · exact fun _ => 1

private theorem recode_inv {U : Type} {A : U → Type} (z : ∀ t,A t → ℂ)
    {i j : U} (e : i = j) (x : A j) :
    z i ((Equiv.cast (congrArg A e)).symm x) = z j x := by
  cases e
  rfl

theorem formalSectorNativeUnit_value (q : (W).Formal) (j : (W).J q.1)
    (present : ∃ a : Occupied W f q.1.1,a.val q.1.2 = j)
    (x : ((W).item q.1).L.T j q.2) :
    n.place.A.subtype (book.formalSectorNativeUnit q j x).val =
      book.nativePointPart q.1.1 q.1.2 j q.2 x /
        book.nativePointPart q.1.1 q.1.2 j q.2 (Classical.arbitrary _) := by
  classical
  let a := Classical.choose present
  let eq := Classical.choose_spec present
  let pos : (W).Positions q.1.1 := ⟨q.1.2,q.2⟩
  let letter : (W).Row q.1.1 a.val pos ≃ ((W).item q.1).L.T j q.2 :=
    Equiv.cast (congrArg (fun z => ((W).item q.1).L.T z q.2) eq)
  let ref : ((W).item q.1).L.T j q.2 := Classical.arbitrary _
  let selected := book.native_point_normalized_units q.1.1 a pos (letter.symm ref)
  have value := Classical.choose_spec selected (letter.symm x)
  rw [formalSectorNativeUnit,dite_eq_left present]
  change n.place.A.subtype ((Classical.choose selected) (letter.symm x)).val = _
  refine value.trans (congrArg₂ (· / ·) ?_ ?_)
  · exact recode_inv (A := fun z => ((W).item q.1).L.T z q.2)
      (fun r => book.nativePointPart q.1.1 q.1.2 r q.2) eq x
  · exact recode_inv (A := fun z => ((W).item q.1).L.T z q.2)
      (fun r => book.nativePointPart q.1.1 q.1.2 r q.2) eq ref

/-- The resulting formal frame is fixed across all input visits. -/
def formalNativeSpinFrame (P : n.Playback) (g : Physical.Group k (Fin G.edges) D)
    (q : (W).Formal) : Pauli.Route.SpinFrame D k :=
  P.formalSpinFrame g q (book.formalSectorNativeUnit q)

end Holant.Oracle.Modular.UniformNormalMenus.NormalBook
