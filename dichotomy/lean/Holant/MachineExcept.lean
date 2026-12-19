import Holant.MachineOption

/-! Catching errors and sequencing exception-valued queries. -/

set_option autoImplicit false
namespace Holant.Oracle.Tape

variable {X : Type} {enc : X → Word}
variable {A B C : X → Type} {a : ∀ x, A x → Word} {b : ∀ x, B x → Word} {c : ∀ x, C x → Word}
variable {v : ∀ x, A x} {w : ∀ x, B x} {u : ∀ x, C x}
variable {z : ∀ x, Except (A x) (B x)}

theorem error (b : ∀ x, B x → Word) (h : Tape enc a v) :
    Tape enc (fun x => err (a x) (b x)) (fun x => Except.error (v x)) :=
  (Builds.const _ [false]).append h.build

theorem ok (a : ∀ x, A x → Word) (h : Tape enc b w) :
    Tape enc (fun x => err (a x) (b x)) (fun x => Except.ok (w x)) :=
  (Builds.const _ [true]).append h.build

theorem splitExcept (h : Tape enc (fun x => err (a x) (b x)) z)
    (he : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (t : ∀ y, A (r y)),
      Computes code (fun y => enc (r y)) → Tape code (fun y => a (r y)) t →
      (∀ y, z (r y) = .error (t y)) → Tape code (fun y => c (r y)) (fun y => u (r y)))
    (ho : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (t : ∀ y, B (r y)),
      Computes code (fun y => enc (r y)) → Tape code (fun y => b (r y)) t →
      (∀ y, z (r y) = .ok (t y)) → Tape code (fun y => c (r y)) (fun y => u (r y))) :
    Tape enc c u := by
  let P := fun x => (err (a x) (b x) (z x)).head? = Option.some true
  have t := h.build.drop (.const _ 1)
  apply Tape.cases P (h.build.head.map (· = Option.some true))
  · have k (y : {x // P x}) : ∃ w, z y.val = .ok w := by
      have p := y.property
      unfold P at p
      cases ht : z y.val with
      | ok w => exact ⟨w,rfl⟩
      | error v => simp [ht,err] at p
    choose w hw using k
    exact ho Subtype.val w (.identity _)
      ((t.pullback Subtype.val).congr (fun y => by rw [hw]; rfl)) hw
  · have k (y : {x // ¬P x}) : ∃ w, z y.val = .error w := by
      have p := y.property
      unfold P at p
      cases ht : z y.val with
      | error w => exact ⟨w,rfl⟩
      | ok v => simp [ht,err] at p
    choose v hv using k
    exact he Subtype.val v (.identity _)
      ((t.pullback Subtype.val).congr (fun y => by rw [hv]; rfl)) hv

theorem bind (h : Tape enc (fun x => err (a x) (b x)) z)
    {f : ∀ x, B x → Except (A x) (C x)}
    (hs : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (t : ∀ y, B (r y)),
      Computes code (fun y => enc (r y)) → Tape code (fun y => b (r y)) t →
      Tape code (fun y => err (a (r y)) (c (r y))) (fun y => f (r y) (t y))) :
    Tape enc (fun x => err (a x) (c x)) (fun x => (z x).bind (f x)) := by
  apply h.splitExcept
  · intro Y code r t hr ht hz
    exact (ht.error (fun y => c (r y))).cong (fun y => by rw [hz]; rfl)
  · intro Y code r t hr ht hz
    exact (hs r t hr ht).cong (fun y => by rw [hz]; rfl)

theorem mapError (h : Tape enc (fun x => err (a x) (b x)) z)
    {f : ∀ x, A x → C x}
    (hs : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (t : ∀ y, A (r y)),
      Computes code (fun y => enc (r y)) → Tape code (fun y => a (r y)) t →
      Tape code (fun y => c (r y)) (fun y => f (r y) (t y))) :
    Tape enc (fun x => err (c x) (b x)) (fun x => (z x).mapError (f x)) := by
  apply h.splitExcept
  · intro Y code r t hr ht hz
    exact ((hs r t hr ht).error (fun y => b (r y))).cong (fun y => by rw [hz]; rfl)
  · intro Y code r t hr ht hz
    exact (ht.ok (fun y => c (r y))).cong (fun y => by rw [hz]; rfl)

end Holant.Oracle.Tape
