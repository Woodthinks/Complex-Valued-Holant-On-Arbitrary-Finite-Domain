import Holant.MachineRegisterSetup

/-!
# Numeric decoding of the mixed label set
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Quadratic.Mixed.WeylNetwork.Setup.Tables
open Oracle
variable {X : Type} {enc : X → Word} {L K : X → Type}
  [∀ x, Field (K x)] {e : Index K} {d b : ℕ}
  {S : ∀ x, Setup d (K x)}
  {N : ∀ x, (S x).register.Naming (L x) d b}
  {l : ∀ x, L x}

def Along (enc : X → Word) (S : ∀ x, Setup d (K x))
    (z : ∀ x, Label (S x).register.G (S x).register.B) :=
  ∀ ⦃Y : Type⦄ ⦃code : Y → Word⦄ (t : Y → X) (i : ∀ y, Fin (S (t y)).n),
    Computes code (fun y => enc (t y)) → Counts code (fun y => (i y).val) →
    Counts code (fun y => (@Fintype.equivFin _ ((S (t y)).register.gf (i y)) (z (t y) (i y)).1).val) ∧
    Counts code (fun y => (@Fintype.equivFin _ ((S (t y)).register.bf (i y)) (z (t y) (i y)).2).val)

theorem labels (h : Tables enc e S) {z : ∀ x, Label (S x).register.G (S x).register.B}
    (read : Along enc S z) :
    Register.Letters enc e (fun x => (S x).register) (fun x => (S x).letters) z where
  view := by
    intro Y code t i u q ht hi hu hq
    let _ : ∀ y, Fintype ((S (t y)).D (i y)) := fun y => (S (t y)).df _
    have w := h t i ht hi
    have p := read t i ht hi
    exact w.letter id u (fun y => (z (t y) (i y)).1)
      (fun y => (z (t y) (i y)).2) q (.identity _) hu p.1 p.2 hq

theorem decode (h : Tables enc e S)
    (active : Tests enc (fun x => ((N x).decode (l x)).isSome = true))
    (input : ∀ {Y : Type} {code : Y → Word} (t : Y → X)
      (z : ∀ y, Label (S (t y)).register.G (S (t y)).register.B),
      Computes code (fun y => enc (t y)) → (∀ y, (N (t y)).decode (l (t y)) = some (z y)) →
      Along code (fun y => S (t y)) z) :
    Register.Decode enc e (fun x => (S x).register) (fun x => (S x).letters) N l where
  active := active
  use t z ht he := (h.read t ht).labels (input t z ht he)

end Holant.Quadratic.Mixed.WeylNetwork.Setup.Tables
