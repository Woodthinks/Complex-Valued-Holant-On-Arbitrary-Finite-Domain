import Holant.MachineWeylDegree
import Holant.MachineWeylWindow
import Holant.MachineWeylBranch

/-!
# Local chart construction with a varying alphabet

The matrix dimension is read and dispatched before a chart is
chosen. The degree bound applies simultaneously to all dimensions.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Holant.Oracle.Chart.Weyl.Table

variable {X : Type} {K D : X → Type} [∀ x, Field (K x)] [∀ x, Fintype (D x)]
    [∀ x, Nonempty (D x)] [∀ x, DecidableEq (D x)]
    {d n : ℕ} {enc : X → Word} {e : Index K} {L Ω I : X → Type}
    [∀ x, Fintype (I x)] [∀ x, Field (L x)] [∀ x, Algebra (K x) (L x)]
    [∀ x, Fintype (L x)] [∀ x, Field (Ω x)] [∀ x, Algebra (K x) (Ω x)] {f : Index L}

def Copies (enc : X → Word) (e : Index K)
    (Q : ∀ x, I x → Matrix (D x × D x) (D x × D x) (K x)) :=
  ∀ ⦃Y : Type⦄ ⦃code : Y → Word⦄ (t : Y → X), Computes code (fun y => enc (t y)) →
    ∀ m : ℕ, ∀ h : ∀ y, Fintype.card (D (t y)) = m,
      MatRead code (e.pull t) (fun y => Cut.copy (Weyl.reframe
        (atSize (D := fun y => D (t y)) h y).symm (Q (t y))))

theorem varying (hl : ∀ x, Fintype.card (D x) ≤ d)
    (hc : Counts enc (fun x => Fintype.card (D x)))
    (bound : Adequate d K Ω n)
    (g : Extension.Indexed enc e f) (hd : ∀ x, n ∣ Module.finrank (K x) (L x))
    {p : X → ℕ} [∀ x, CharP (L x) (p x)] (hp : ∀ x, d < p x)
    {Q : ∀ x, I x → Matrix (D x × D x) (D x × D x) (K x)}
    (size : ∀ x, Fintype.card (I x) = (Fintype.card (D x)) ^ 2)
    (cut : ∀ x, Cut (Q x))
    (hq : Copies enc e Q)
    (app : ∀ x, Applicable (Fintype.card (D x))
      (fun i => (Q x i).map (algebraMap (K x) (Ω x)))) :
    ∃ u : ∀ x, Table d (D x) (L x), Window enc f u ∧
      ∀ x, Fintype.card (u x).tag.2.T ≤ Fintype.card (D x) ∧
        (u x).Fits (fun i => (Q x i).map (algebraMap (K x) (L x))) := by
  let j : X → Fin d := fun x => ⟨Fintype.card (D x) - 1,
    Nat.lt_of_lt_of_le (Nat.sub_lt Fintype.card_pos Nat.one_pos) (hl x)⟩
  have k : Known false (fun _ => True) enc j :=
    (hc.limited hl).determines fun x y h => Fin.ext (congrArg (· - 1) h)
  refine Window.find (D := D) (d := d) (e := f) k (fun x u =>
    Fintype.card u.tag.2.T ≤ Fintype.card (D x) ∧
      u.Fits (fun i => (Q x i).map (algebraMap (K x) (L x)))) ?_
  intro b
  let Y := {x // j x = b}
  let t : Y → X := Subtype.val
  have h (y : Y) : Fintype.card (D (t y)) = b.val+1 := by
    rw [← y.property]
    exact (Nat.sub_add_cancel Fintype.card_pos).symm
  have z : Computes (fun y => enc (t y)) (fun y => enc (t y)) := .identity _
  exact branch (D := fun y => D (t y)) (Ω := fun y => Ω (t y)) (p := fun y => p (t y))
    (I := fun y => I (t y)) (Q := fun y => Q (t y))
    h b.isLt (bound.read t b) (g.read t z) (fun y => hd (t y)) (fun y => hp (t y))
    (fun y => size (t y)) (fun y => cut (t y)) (hq t z _ h) (fun y => app (t y))

end Holant.Oracle.Chart.Weyl.Table
