import Holant.MachineFiniteLetters

/-!
# Numeric interface for a varying family of Weyl tables
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart.Weyl.Table
variable {X Y : Type} {d : ℕ} {K : X → Type} [∀ x, Field (K x)]
  {enc : X → Word} {code : Y → Word} {e : Index K}

structure Window (enc : X → Word) (e : Index K)
    {D : X → Type} [∀ x, Fintype (D x)] (u : ∀ x, Table d (D x) (K x)) : Prop where
  tag : Known false (fun _ => True) enc (fun x => (u x).tag)
  width : Counts enc (fun x => Fintype.card (D x))
  matrix : ∀ {Y : Type} {code : Y → Word} (t : Y → X)
    (v : ∀ y, D (t y)) (z : ∀ y, (u (t y)).tag.1.T),
    Computes code (fun y => enc (t y)) →
    Counts code (fun y => (Fintype.equivFin _ (v y)).val) →
    Counts code (fun y => (Fintype.equivFin _ (z y)).val) →
    (e.pull t).Item false (fun _ => True) code (fun y => (u (t y)).U (v y) (z y)) ∧
    (e.pull t).Item false (fun _ => True) code (fun y => (u (t y)).V (z y) (v y))
  letter : ∀ {Y : Type} {code : Y → Word} (t : Y → X)
    (s z : ∀ y, (u (t y)).tag.1.T) (b : ∀ y, (u (t y)).tag.2.T) (q : Y → Bool),
    Computes code (fun y => enc (t y)) →
    Counts code (fun y => (Fintype.equivFin _ (s y)).val) →
    Counts code (fun y => (Fintype.equivFin _ (z y)).val) →
    Counts code (fun y => (Fintype.equivFin _ (b y)).val) →
    Known false (fun _ => True) code q →
    Counts code (fun y => (Fintype.equivFin _ (s y + z y)).val) ∧
    (e.pull t).Item false (fun _ => True) code (fun y =>
      (u (t y)).P.val (if q y then -(b y) else b y) (s y))

theorem Window.read {D : X → Type} [∀ x, Fintype (D x)] {u : ∀ x, Table d (D x) (K x)}
    (h : Window enc e u) (t : Y → X) (ht : Computes code (fun y => enc (t y))) :
    Window code (e.pull t) (D := fun y => D (t y)) (fun y => u (t y)) where
  tag := h.tag.read _ ht
  width := h.width.read _ ht
  matrix a v z ha := h.matrix (t ∘ a) v z (ht.read _ ha)
  letter a s z b q ha := h.letter (t ∘ a) s z b q (ht.read _ ha)

theorem Readable.window {D : Type} [Fintype D] {u : ∀ x, Table d D (K x)}
    (h : Readable enc e u) : Window enc e (D := fun _ => D) u where
  tag := h.kind
  width := .const _ _
  matrix := by
    intro Y code t v z ht hv hz
    apply (h.read t ht).matrix v z _ hz
    have g := hv.limited (a := Fintype.card D) (fun y => (Fintype.equivFin _ (v y)).isLt.le)
    exact g.determines fun _ _ eq => (Fintype.equivFin _).injective (Fin.ext eq)
  letter t s z b q ht := (h.read t ht).letter s z b q

end Holant.Oracle.Chart.Weyl.Table
