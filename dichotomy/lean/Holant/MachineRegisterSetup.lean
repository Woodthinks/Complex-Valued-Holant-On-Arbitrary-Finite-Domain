import Holant.MachineRegisterPorts
import Holant.MachineFiniteWindow

/-!
# Local access supplied by a family of search windows
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Quadratic.Mixed.WeylNetwork.Setup
open Oracle Oracle.Chart.Weyl

variable {X Y : Type} {enc : X → Word} {code : Y → Word} {L K : X → Type}
  [∀ x, Field (K x)] {e : Index K} {d w b : ℕ}
  {S : ∀ x, Setup d (K x)}

abbrev raw {k : Type} [Field k] (s : Setup d k) : s.register.Enumeration :=
  fun _ => Fintype.equivFin _

abbrev letters {k : Type} [Field k] (s : Setup d k) : s.register.Lettering :=
  fun _ => Fintype.equivFin _

def Tables (enc : X → Word) (e : Index K) (S : ∀ x, Setup d (K x)) :=
  ∀ ⦃Y : Type⦄ ⦃code : Y → Word⦄ (t : Y → X) (i : ∀ y, Fin (S (t y)).n),
    Computes code (fun y => enc (t y)) → Counts code (fun y => (i y).val) →
    Table.Window code (e.pull t) (D := fun y => (S (t y)).D (i y))
      (fun y => (S (t y)).table (i y))

theorem fits_card {k : Type} [Field k] (s : Setup d k) (i : Fin s.n) :
    Fintype.card (s.D i) ≤ d :=
  (Coordinates.card (s.fits i)).symm.le.trans (s.table i).tag.1.bound

namespace Tables
variable (h : Tables enc e S)
include h

theorem read (t : Y → X) (ht : Computes code (fun y => enc (t y))) :
    Tables code (e.pull t) (fun y => S (t y)) := by
  intro Z src r i hr hi
  exact h (t ∘ r) i (ht.read r hr) hi

theorem program (wires : Counts enc (fun x => (S x).n))
    (gates : Counts enc (fun x => (S x).v))
    (short : ∀ x i, (S x).r i ≤ w)
    (arity : ∀ {Y : Type} {code : Y → Word} (t : Y → X) (i : ∀ y, Fin (S (t y)).v),
      Computes code (fun y => enc (t y)) → Counts code (fun y => (i y).val) →
      Counts code (fun y => (S (t y)).r (i y)))
    (port : ∀ {Y : Type} {code : Y → Word} (t : Y → X) (i : ∀ y, Fin (S (t y)).v)
      (j : ∀ y, Fin ((S (t y)).r (i y))),
      Computes code (fun y => enc (t y)) → Counts code (fun y => (i y).val) →
      Counts code (fun y => (j y).val) →
      Counts code (fun y => ((S (t y)).p ⟨i y,j y⟩).1.val) ∧
      Known false (fun _ => True) code (fun y => ((S (t y)).p ⟨i y,j y⟩).2))
    (scalar : ∀ {Y : Type} {code : Y → Word} (t : Y → X) (i : ∀ y, Fin (S (t y)).v),
      Computes code (fun y => enc (t y)) → Counts code (fun y => (i y).val) →
      (e.pull t).Item false (fun _ => True) code (fun y => (S (t y)).scale (i y)))
    (ket : ∀ {Y : Type} {code : Y → Word} (t : Y → X) (i : ∀ y, Fin (S (t y)).v)
      (u : ∀ y, Mixed.State (S (t y)).p (S (t y)).D (i y)),
      Computes code (fun y => enc (t y)) → Counts code (fun y => (i y).val) →
      Positions code (fun y => Register.hereD (R := (S (t y)).register) (S (t y)).raw (i y)) u →
      (e.pull t).Item false (fun _ => True) code (fun y => (S (t y)).f (i y) (u y))) :
    Register.Program enc e (fun x => (S x).register) (fun x => (S x).raw)
      (fun x => (S x).letters) d w where
  narrow x i := (S x).fits_card i
  short := short
  wires := wires
  gates := gates
  alphabet := by
    intro Y code t i ht hi
    let _ : ∀ y, Fintype ((S (t y)).D (i y)) := fun y => (S (t y)).df _
    exact ⟨(h t i ht hi).width,(h t i ht hi).tag.number (fun z => Fintype.card z.1.T)⟩
  arity := arity
  endAt := port
  scalar := scalar
  ket := ket
  chart := by
    intro Y code t i u z ht hi hu hz
    let _ : ∀ y, Fintype ((S (t y)).D (i y)) := fun y => (S (t y)).df _
    exact (h t i ht hi).matrix id u z (.identity _) hu hz

end Tables
end Holant.Quadratic.Mixed.WeylNetwork.Setup
