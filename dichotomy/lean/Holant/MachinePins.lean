import Holant.MachineRows

/-! Elementary manipulations of partial assignments. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle
open Encoding Transitions ClassicalSum

theorem Tape.opt_injective {A : Type} {a : A → Word} (h : Function.Injective a) :
    Function.Injective (Tape.opt a) := by
  intro v w
  cases v <;> cases w <;> simp [Tape.opt,h.eq_iff]

namespace Catalogued

variable {X : Type} {enc : X → Word} {d : ℕ} {S : X → Schema}
variable {A : ∀ x, (S x).I → Type} {a : ∀ x i, A x i → Word}
variable {i : ∀ x, (S x).I} (h : Catalogued enc S d)
include h

theorem patch {v : ∀ x i, A x i} {w : ∀ x, A x (i x)}
    (hv : Tape enc (fun x => (S x).tuple (a x)) v)
    (hi : Tape enc (fun x => (S x).name) i)
    (hw : Tape enc (fun x => a x (i x)) w) :
    Tape enc (fun x => (S x).tuple (a x)) (fun x => Function.update (v x) (i x) (w x)) := by
  apply h.tuple
  intro Y code r j hr hj
  apply Tape.cases _ (hj.eq (hi.read r hr) (fun y => (S (r y)).unique))
  · apply ((hw.read r hr).build.pullback Subtype.val).congr
    intro y
    dsimp only
    rw [y.property,Function.update_self]
  · apply (((h.read r hr).access (hv.read r hr) hj).build.pullback Subtype.val).congr
    intro y
    dsimp only
    rw [Function.update_of_ne y.property]

theorem update {v : ∀ x, Row (S x).D} {w : ∀ x, (S x).D (i x)}
    (hv : Tape enc (fun x => (S x).row) v) (hi : Tape enc (fun x => (S x).name) i)
    (hw : Tape enc (fun x => (S x).letter (i x)) w) :
    Tape enc (fun x => (S x).row) (fun x => Function.update (v x) (i x) (w x)) :=
  h.patch (a := fun x => (S x).letter) hv hi hw

variable {p q : ∀ x, Pins (S x).D}

theorem prescribe {w : ∀ x, Option ((S x).D (i x))}
    (hp : Tape enc (fun x => (S x).pins) p) (hi : Tape enc (fun x => (S x).name) i)
    (hw : Tape enc (fun x => Tape.opt ((S x).letter (i x))) w) :
    Tape enc (fun x => (S x).pins) (fun x => Function.update (p x) (i x) (w x)) :=
  h.patch (a := fun x i => Tape.opt ((S x).letter i)) hp hi hw

theorem emptyPins : Tape enc (fun x => (S x).pins) (fun x => Learning.emptyPins (S x).D) :=
  h.pins (fun _ _ _ _ => Tape.none _ _)

theorem onlyAt {w : ∀ x, (S x).D (i x)}
    (hi : Tape enc (fun x => (S x).name) i)
    (hw : Tape enc (fun x => (S x).letter (i x)) w) :
    Tape enc (fun x => (S x).pins) (fun x => Learning.onlyAt (i x) (w x)) :=
  h.prescribe h.emptyPins hi hw.some

theorem combine (hp : Tape enc (fun x => (S x).pins) p)
    (hq : Tape enc (fun x => (S x).pins) q) :
    Tape enc (fun x => (S x).pins) (fun x => ClassicalSum.combine (p x) (q x)) := by
  apply h.pins
  intro Y code r j hr hj
  have a := (h.read r hr).pin (hp.read r hr) hj
  have b := (h.read r hr).pin (hq.read r hr) hj
  apply (a.elimOption (fun _ v => some v) b (fun _ _ _ hv => hv.some)).cong
  intro y
  unfold ClassicalSum.combine
  cases p (r y) (j y) <;> rfl

theorem compatible {v : ∀ x, Row (S x).D}
    (hp : Tape enc (fun x => (S x).pins) p) (hv : Tape enc (fun x => (S x).row) v)
    (hi : Tape enc (fun x => (S x).name) i) :
    Tests enc (fun x => p x (i x) = none ∨ p x (i x) = some (v x (i x))) := by
  have a := h.pin hp hi
  have b := (h.cell hv hi).some
  have inj := fun x => Tape.opt_injective ((S x).distinct (i x))
  exact (a.eq (.none _ _) inj).or (a.eq b inj)

theorem meets {v : ∀ x, Row (S x).D}
    (hp : Tape enc (fun x => (S x).pins) p) (hv : Tape enc (fun x => (S x).row) v) :
    Tests enc (fun x => Meets (p x) (v x)) :=
  h.all (p := fun x i => p x i = none ∨ p x i = some (v x i))
    (fun r _ hr hi => (h.read r hr).compatible (hp.read _ hr) (hv.read _ hr) hi)

end Catalogued
end Holant.Oracle
