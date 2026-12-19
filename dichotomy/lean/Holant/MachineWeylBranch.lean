import Holant.MachineWeylRename
import Holant.MachineWeylCopy

/-!
# A branch of the chart search for fixed physical dimension
-/

set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace Holant.Oracle.Chart.Weyl.Table
open Matrix

variable {X : Type} {K D : X → Type} [∀ x, Field (K x)] [∀ x, Fintype (D x)]
  {d m : ℕ} {enc : X → Word} {e : Index K}

def atSize (h : ∀ x, Fintype.card (D x) = m) (x : X) : D x ≃ Fin m :=
  (Fintype.equivFin _).trans (finCongr (h x))

theorem Window.atSize (h : ∀ x, Fintype.card (D x) = m)
    {u : ∀ x, Table d (Fin m) (K x)} (hu : Window enc e (D := fun _ => Fin m) u) :
    Window enc e (D := D) (fun x => (u x).reframe (Table.atSize h x)) where
  tag := hu.tag
  width := (Unary.const _ m).cong (fun x => (h x).symm)
  matrix := by
    intro Y code t v z ht hv hz
    have b : Counts code (fun y => (Table.atSize h (t y) (v y)).val) := hv
    have a := b.limited (a := m) (fun y => (Table.atSize h (t y) (v y)).isLt.le)
    have c : Known false (fun _ => True) code (fun y => Table.atSize h (t y) (v y)) :=
      a.determines (fun _ _ he => Fin.ext he)
    exact hu.matrix t _ z ht (c.number fun i => (Fintype.equivFin _ i).val) hz
  letter := hu.letter

variable [∀ x, DecidableEq (D x)] [NeZero m]
  {n : ℕ} {L Ω I : X → Type} [∀ x, Fintype (I x)]
  [∀ x, Field (L x)] [∀ x, Algebra (K x) (L x)] [∀ x, Fintype (L x)]
  [∀ x, Field (Ω x)] [∀ x, Algebra (K x) (Ω x)] {f : Index L}

theorem branch (h : ∀ x, Fintype.card (D x) = m) (hl : m ≤ d)
    (bound : ∀ s : Choice m, (systems (Fin m) (Fin (m^2)) s).Sufficient K Ω n)
    (g : Extension.Indexed enc e f) (hd : ∀ x, n ∣ Module.finrank (K x) (L x))
    {p : X → ℕ} [∀ x, CharP (L x) (p x)] (hp : ∀ x, d < p x)
    {Q : ∀ x, I x → Matrix (D x × D x) (D x × D x) (K x)}
    (size : ∀ x, Fintype.card (I x) = (Fintype.card (D x)) ^ 2)
    (cut : ∀ x, Cut (Q x))
    (hq : MatRead enc e (fun x => Cut.copy (Weyl.reframe (atSize h x).symm (Q x))))
    (app : ∀ x, Applicable (Fintype.card (D x))
      (fun i => (Q x i).map (algebraMap (K x) (Ω x)))) :
    ∃ u : ∀ x, Table d (D x) (L x), Window enc f (D := D) u ∧
      ∀ x, Fintype.card (u x).tag.2.T ≤ Fintype.card (D x) ∧
        (u x).Fits (fun i => (Q x i).map (algebraMap (K x) (L x))) := by
  have b : ∀ s : Choice (Fintype.card (Fin m)),
      (systems (Fin m) (Fin (m^2)) s).Sufficient K Ω n := by
    rwa [Fintype.card_fin]
  let P := fun x => Weyl.reframe (atSize h x).symm (Q x)
  have a (x) : Applicable (Fintype.card (Fin m))
      (fun i => (P x i).map (algebraMap (K x) (Ω x))) := by
    rw [show Fintype.card (Fin m) = Fintype.card (D x) from (Fintype.card_fin m).trans (h x).symm]
    exact (app x).reframe (atSize h x).symm
  obtain ⟨u,hu,v⟩ := from_copy ((Fintype.card_fin m).le.trans hl) b g hd hp
    (Q := P) (fun x => by rw [size,h]) (fun x => cut_reframe _ (cut x)) hq a
  refine ⟨fun x => (u x).reframe (atSize h x),hu.atSize h,fun x => ⟨?_,?_⟩⟩
  · exact (v x).1.trans_eq ((Fintype.card_fin _).trans (h x).symm)
  · have t := (v x).2.reframe (atSize h x)
    have y : Weyl.reframe (atSize h x) (fun i => (P x i).map (algebraMap (K x) (L x))) =
        fun i => (Q x i).map (algebraMap (K x) (L x)) := by
      funext i
      ext ⟨j,k⟩ ⟨l,z⟩
      simp [P,Weyl.reframe]
    rwa [y] at t

end Holant.Oracle.Chart.Weyl.Table
