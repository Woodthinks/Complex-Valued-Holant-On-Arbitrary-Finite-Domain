import Holant.MachineRegisterProgram

/-!
# Reading one active line label

At a wire the translated letter and the two oriented character
values are read. Inactive labels can be detected before opening any
of their individual coordinates.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Quadratic.Mixed.WeylNetwork.Register
open Oracle

variable {X Y : Type} {enc : X → Word} {code : Y → Word} {L K : X → Type}
  [∀ x, Field (K x)] {e : Index K} {R : ∀ x, Register (K x)} {d w b : ℕ}
  {a : ∀ x, (R x).Enumeration} {c : ∀ x, (R x).Lettering}

theorem Program.read (h : Program enc e R a c d w) (t : Y → X)
    (ht : Computes code (fun y => enc (t y))) :
    Program code (e.pull t) (fun y => R (t y)) (fun y => a (t y)) (fun y => c (t y)) d w where
  narrow _ := h.narrow _
  short _ := h.short _
  wires := h.wires.read _ ht
  gates := h.gates.read _ ht
  alphabet q i hq hi := h.alphabet (t ∘ q) i (ht.read _ hq) hi
  arity q i hq hi := h.arity (t ∘ q) i (ht.read _ hq) hi
  endAt q i j hq hi hj := h.endAt (t ∘ q) i j (ht.read _ hq) hi hj
  scalar q i hq hi := h.scalar (t ∘ q) i (ht.read _ hq) hi
  ket q i u hq hi hu := h.ket (t ∘ q) i u (ht.read _ hq) hi hu
  chart q i u z hq hi hu hz := h.chart (t ∘ q) i u z (ht.read _ hq) hi hu hz

structure Letters (enc : X → Word) (e : Index K) (R : ∀ x, Register (K x))
    (c : ∀ x, (R x).Lettering) (z : ∀ x, Label (R x).G (R x).B) : Prop where
  view : ∀ {Y : Type} {code : Y → Word} (t : Y → X) (j : ∀ y, Fin (R (t y)).n)
    (u : ∀ y, (R (t y)).G (j y)) (q : Y → Bool),
    Computes code (fun y => enc (t y)) → Counts code (fun y => (j y).val) →
    Counts code (fun y => (c (t y) (j y) (u y)).val) →
    Known false (fun _ => True) code q →
    Counts code (fun y => (c (t y) (j y) (u y + (z (t y) (j y)).1)).val) ∧
    (e.pull t).Item false (fun _ => True) code (fun y => ((R (t y)).P (j y)).val
      (if q y then -(z (t y) (j y)).2 else (z (t y) (j y)).2) (u y))

structure Decode (enc : X → Word) (e : Index K) (R : ∀ x, Register (K x))
    (c : ∀ x, (R x).Lettering) (N : ∀ x, (R x).Naming (L x) d b)
    (l : ∀ x, L x) : Prop where
  active : Tests enc (fun x => ((N x).decode (l x)).isSome = true)
  use : ∀ {Y : Type} {code : Y → Word} (t : Y → X) (z : ∀ y, Label (R (t y)).G (R (t y)).B),
    Computes code (fun y => enc (t y)) → (∀ y, (N (t y)).decode (l (t y)) = some (z y)) →
    Letters code (e.pull t) (fun y => R (t y)) (fun y => c (t y)) z

end Holant.Quadratic.Mixed.WeylNetwork.Register
