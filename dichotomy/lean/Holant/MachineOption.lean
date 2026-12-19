import Holant.MachineTape

/-! Typed case analysis, including missing values and explicit failures. -/

set_option autoImplicit false
namespace Holant.Oracle.Tape

variable {X : Type} {enc : X → Word}
variable {A B C : X → Type} {a : ∀ x, A x → Word} {b : ∀ x, B x → Word} {c : ∀ x, C x → Word}
variable {v : ∀ x, A x} {w : ∀ x, B x} {u : ∀ x, C x}
variable {o : ∀ x, Option (A x)} {z : ∀ x, Except (A x) (B x)}

theorem none (enc : X → Word) (a : ∀ x, A x → Word) :
    Tape enc (fun x => opt (a x)) (fun _ => Option.none) := Builds.const _ []

theorem some (h : Tape enc a v) :
    Tape enc (fun x => opt (a x)) (fun x => Option.some (v x)) :=
  (Builds.const _ [true]).append h.build

theorem isSome (h : Tape enc (fun x => opt (a x)) o) :
    Tests enc (fun x => (o x).isSome) := by
  apply (h.build.head.map (fun t => t.getD false)).cong
  intro x
  cases o x <;> rfl

theorem get (h : Tape enc (fun x => opt (a x)) o)
    (p : ∀ x, (o x).isSome) : Tape enc a (fun x => (o x).get (p x)) := by
  apply (h.build.drop (.const _ 1)).congr
  intro x
  exact congrArg (fun z => (opt (a x) z).drop 1) (Option.some_get (p x)).symm

theorem splitOption (h : Tape enc (fun x => opt (a x)) o)
    (hn : ∀ {Y : Type} {code : Y → Word} (r : Y → X),
      Computes code (fun y => enc (r y)) → (∀ y, o (r y) = .none) →
      Tape code (fun y => b (r y)) (fun y => w (r y)))
    (hs : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (t : ∀ y, A (r y)),
      Computes code (fun y => enc (r y)) → Tape code (fun y => a (r y)) t →
      (∀ y, o (r y) = .some (t y)) → Tape code (fun y => b (r y)) (fun y => w (r y))) :
    Tape enc b w := by
  apply Tape.cases (fun x => (o x).isSome = true) (h.isSome.map (· = true))
  · let r := fun y : {x // (o x).isSome = true} => y.val
    have k := (h.read r (.identity _)).get (fun y => y.property)
    exact hs r _ (.identity _) k (fun y => (Option.some_get y.property).symm)
  · exact hn Subtype.val (.identity _) (fun y => by simpa using y.property)

theorem elimOption (h : Tape enc (fun x => opt (a x)) o)
    (f : ∀ x, A x → B x) (hn : Tape enc b w)
    (hs : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (t : ∀ y, A (r y)),
      Computes code (fun y => enc (r y)) → Tape code (fun y => a (r y)) t →
      Tape code (fun y => b (r y)) (fun y => f (r y) (t y))) :
    Tape enc b (fun x => (o x).elim (w x) (f x)) := by
  apply h.splitOption
  · intro Y code r hr ho
    exact (hn.read r hr).cong (fun y => by rw [ho]; rfl)
  · intro Y code r t hr ht ho
    exact (hs r t hr ht).cong (fun y => by rw [ho]; rfl)

theorem mapOption (h : Tape enc (fun x => opt (a x)) o)
    {f : ∀ x, A x → B x}
    (hs : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (t : ∀ y, A (r y)),
      Computes code (fun y => enc (r y)) → Tape code (fun y => a (r y)) t →
      Tape code (fun y => b (r y)) (fun y => f (r y) (t y))) :
    Tape enc (fun x => opt (b x)) (fun x => (o x).map (f x)) := by
  apply (h.elimOption (fun x v => Option.some (f x v)) (.none _ b)
    (fun r t hr ht => (hs r t hr ht).some)).cong
  intro x
  cases o x <;> rfl

theorem getD (h : Tape enc (fun x => opt (a x)) o) (hv : Tape enc a v) :
    Tape enc a (fun x => (o x).getD (v x)) := by
  apply (h.elimOption (fun _ t => t) hv (fun _ _ _ ht => ht)).cong
  intro x
  cases o x <;> rfl

theorem filterOption (h : Tape enc (fun x => opt (a x)) o)
    {p : ∀ x, A x → Bool}
    (hp : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (t : ∀ y, A (r y)),
      Computes code (fun y => enc (r y)) → Tape code (fun y => a (r y)) t →
      Tests code (fun y => p (r y) (t y))) :
    Tape enc (fun x => opt (a x)) (fun x => (o x).filter (p x)) := by
  apply (h.elimOption (fun x v => if p x v then Option.some v else Option.none)
    (.none _ a) (fun r t hr ht =>
      choose ((hp r t hr ht).map (· = true)) ht.some (.none _ _))).cong
  intro x
  cases o x <;> rfl

end Holant.Oracle.Tape
