import Holant.MachineFiniteTags

/-!
# Matrix and character access from the search-table interface
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart.Weyl.Table.Readable
variable {X Y D : Type} {d : ℕ} {K : X → Type} [∀ x, Field (K x)]
  {enc : X → Word} {code : Y → Word} {e : Index K}
  {u : ∀ x, Table d D (K x)} (h : Readable enc e u)
include h

theorem read (t : Y → X) (ht : Computes code (fun y => enc (t y))) :
    Readable code (e.pull t) (fun y => u (t y)) :=
  ⟨h.kind.read _ ht,h.entries.read _ ht⟩

theorem matrix (v : X → D) (z : ∀ x, (u x).tag.1.T)
    (hv : Known false (fun _ => True) enc v)
    (hz : Counts enc (fun x => (Fintype.equivFin _ (z x)).val)) :
    e.Item false (fun _ => True) enc (fun x => (u x).U (v x) (z x)) ∧
    e.Item false (fun _ => True) enc (fun x => (u x).V (z x) (v x)) := by
  have g := h.kind.typed (A := fun i => i.1.T) (a := z) hz (d := d)
    (fun _ => Catalogue.bound _)
  constructor
  · exact h.entries.entry (u := fun x => .inl (v x,z x))
      (hv.map₂ g (W := Σ i : Choice d, Choices D i) fun a b => ⟨b.1,.inl (a,b.2)⟩)
  exact h.entries.entry (u := fun x => .inr (.inl (z x,v x)))
    (hv.map₂ g (W := Σ i : Choice d, Choices D i) fun a b => ⟨b.1,.inr (.inl (b.2,a))⟩)

theorem letter (s z : ∀ x, (u x).tag.1.T) (b : ∀ x, (u x).tag.2.T) (q : X → Bool)
    (hs : Counts enc (fun x => (Fintype.equivFin _ (s x)).val))
    (hz : Counts enc (fun x => (Fintype.equivFin _ (z x)).val))
    (hb : Counts enc (fun x => (Fintype.equivFin _ (b x)).val))
    (hq : Known false (fun _ => True) enc q) :
    Counts enc (fun x => (Fintype.equivFin _ (s x + z x)).val) ∧
    e.Item false (fun _ => True) enc (fun x =>
      (u x).P.val (if q x then -(b x) else b x) (s x)) := by
  have g := h.kind.typed (A := fun i => i.1.T) (a := s) hs (d := d)
    (fun _ => Catalogue.bound _)
  have t := h.kind.typed (A := fun i => i.1.T) (a := z) hz (d := d)
    (fun _ => Catalogue.bound _)
  have l := h.kind.typed (A := fun i => i.2.T) (a := b) hb (d := d)
    (fun _ => Catalogue.bound _)
  constructor
  · exact (g.together t).number fun p => (Fintype.equivFin p.1.1.T (p.2.1 + p.2.2)).val
  exact h.entries.entry (u := fun x => .inr (.inr ((if q x then -(b x) else b x),s x)))
    (hq.map₂ (l.together g) (W := Σ i : Choice d, Choices D i) fun r p =>
      ⟨p.1,.inr (.inr ((if r then -p.2.1 else p.2.1),p.2.2))⟩)

end Holant.Oracle.Chart.Weyl.Table.Readable
