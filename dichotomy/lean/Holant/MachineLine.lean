import Holant.MachineEigen

/-!
# Local programs for line coefficients

A decoder declares whether the ambient label is active. On active
labels the programs read two vectors for each local gate. The resulting
scalar is obtained by multiplying the local eigenvalue tests.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle
open Quadratic.Mixed
attribute [local instance] portFinite portGroup portDecidable

variable {X : Type} {enc : X → Word} {A : X → Type} {B : X → Type*} {a : ∀ x, A x → Word}

theorem Tape.optional {v : ∀ x, A x} {o : ∀ x, Option (B x)}
    (h : Tests enc (fun x => (o x).isSome = true))
    (hn : ∀ {Y : Type} {code : Y → Word} (r : Y → X), Computes code (fun y => enc (r y)) →
      (∀ y, o (r y) = Option.none) → Tape code (fun y => a (r y)) (fun y => v (r y)))
    (hs : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (u : ∀ y, B (r y)),
      Computes code (fun y => enc (r y)) → (∀ y, o (r y) = Option.some (u y)) →
      Tape code (fun y => a (r y)) (fun y => v (r y))) :
    Tape enc a v := by
  apply Tape.cases _ h
  · exact hs Subtype.val (fun y => (o y.val).get y.property) (.identity _)
      (fun y => (Option.some_get y.property).symm)
  · exact hn Subtype.val (.identity _) (fun y => by simpa using y.property)

variable {d b : ℕ} {L K : X → Type} [∀ x, Field (K x)] {e : Index K}
variable {F : ∀ x, Quadratic.Mixed.Frame (L x) (K x) d b} {l : ∀ x, L x}

structure LineData (enc : X → Word) {L K : X → Type} [∀ x, Field (K x)] (e : Index K)
    (F : ∀ x, Quadratic.Mixed.Frame (L x) (K x) d b) (l : ∀ x, L x) : Prop where
  decoded : Tests enc (fun x => ((F x).decode (l x)).isSome = true)
  test : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (s : ∀ y, Label (F (r y)).D (F (r y)).B)
    (i : ∀ y, Fin (F (r y)).v),
    Computes code (fun y => enc (r y)) → (∀ y, (F (r y)).decode (l (r y)) = some (s y)) →
    Counts code (fun y => (i y).val) →
    Equations code (e.pull r)
      (fun y x => ((F (r y)).C (i y)).val (frequency (F (r y)).p (s y) (i y)) x *
        (F (r y)).ket (i y) x)
      (fun y x => (F (r y)).ket (i y) (x + shift (F (r y)).p (s y) (i y)))

variable [∀ x, Fintype (K x)] [∀ x, DecidableEq (K x)]

theorem LineData.line (h : LineData enc e F l) (g : e.RingOps false (fun _ => True) enc)
    (n : Counts enc (fun x => (F x).v)) :
    e.Item false (fun _ => True) enc (fun x => (F x).line (l x)) := by
  apply Tape.item
  apply Tape.optional h.decoded
  · intro Y code r hr he
    exact (g.zero.read r hr).tape.cong (fun y => by simp [Quadratic.Mixed.Frame.line,he])
  · intro Y code r s hr he
    have p : (e.pull r).Item false (fun _ => True) code (fun y =>
        lineEntry (F (r y)).p (F (r y)).C (F (r y)).ket (F (r y)).views (s y)) := by
      unfold lineEntry
      apply (g.read r hr).product (n.read _ hr)
      intro Z src q i hq hi
      have u := hr.read q hq
      have a := h.test (r ∘ q) (fun z => s (q z)) i u (fun z => he _) hi
      apply (a.select (g.read _ u)).cong
      intro z
      obtain ⟨w,t⟩ := (F (r (q z))).dual
      exact eigenSum_read _ _ (w (i z)) _ _ _ ((F (r (q z))).cover _) (t _).1 (t _).2.1
    exact p.tape.cong (fun y => by simp [Quadratic.Mixed.Frame.line,he])

end Holant.Oracle
