import Holant.ClassicalSectorTuple

/-! The sector components use independent copies of their actual physical
line registers. The combined tuple is a physical Code, and each tuple
component can be compared with the physical block tag. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace Holant.Pauli.Display.SectorTuple
open Matrix Channel Cook.Directed Conditional ClassicalSum
open scoped Classical
attribute [local instance] tupleSort

variable {C D X K : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype K] [DecidableEq K] {G : Bundle C} {S : Set (Gate G D)}
  {L : K → Type} [∀ k,Fintype (L k)] (H : Physical S)
  (Q : Placement C D X) (line : ∀ k,L k → Op X)
  (code : ∀ k,Code S Q (line k))

def physicalCatalog : Catalog S L where
  A := fun _ => X
  P := fun _ => Q
  E := line
  code := code

omit [DecidableEq D] [Nonempty D] [DecidableEq X] [Nonempty X] [Fintype K] [DecidableEq K] in
omit [DecidableEq D] [Nonempty D] [DecidableEq X] [Nonempty X] in
include code in
theorem physicalLetter_bound (j : K) : Fintype.card (L j) ≤ Fintype.card X :=
  (code j).sectors.bound

include code in
omit [DecidableEq D] [Nonempty D] [DecidableEq X] [Nonempty X] in
theorem physicalTuple_card_bound :
    Fintype.card (∀ j,L j) ≤ Fintype.card X ^ Fintype.card K := by
  rw [Fintype.card_pi]
  calc
    _ ≤ ∏ _ : K,Fintype.card X := Finset.prod_le_prod
      (fun j _ => physicalLetter_bound Q line code j)
    _ = _ := by simp

include H in
theorem physicalTuple_code :
    Code S ((physicalCatalog Q line code).place id) ((physicalCatalog Q line code).sectors id) :=
  (physicalCatalog Q line code).joint H id

include H in
theorem physicalTuple_watch (j : K) :
    (((physicalCatalog Q line code).place id).pair Q).Allows S
      (Register.control ((physicalCatalog Q line code).sectors id) (fun row => line j (row j))) :=
  (physicalCatalog Q line code).watch H id j

variable {Y T : Type} [Fintype Y] [DecidableEq Y] [Fintype T] [DecidableEq T]
  {P : Placement C D Y} {B : T → Op Y} (block : Code S P B)
  (tag : ∀ j,L j → T) (reads : ∀ j,Reads S Q (line j) P B (tag j))

include H block reads in
/-- One physical comparison for every tuple component. -/
theorem physicalTuple_tag_relation (j : K) :
    (P.pair ((physicalCatalog Q line code).place id)).Allows S
      (Reader.controlled B ((physicalCatalog Q line code).sectors id)
        (fun sector row => if sector = tag j (row j) then 1 else 0)) := by
  have read : Reads S ((physicalCatalog Q line code).place id)
      ((physicalCatalog Q line code).sectors id) Q (line j) (fun row => row j) :=
    physicalTuple_watch H Q line code j
  have observed : Reads S ((physicalCatalog Q line code).place id)
      ((physicalCatalog Q line code).sectors id) P B (fun row => tag j (row j)) :=
    Reads.control (P := (physicalCatalog Q line code).place id)
      (E := (physicalCatalog Q line code).sectors id) (R := P) (U := fun a => B (tag j a))
      H (code j) read (reads j)
  exact Display.link (P := P) (Q := (physicalCatalog Q line code).place id)
    (E := B) (F := (physicalCatalog Q line code).sectors id)
    H block id (fun row => tag j (row j)) block.copy observed

end Holant.Pauli.Display.SectorTuple
