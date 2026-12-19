import Holant.MachineFiniteWindow

/-!
# Compiling disjoint chart searches

A bounded physical dimension is a finite decision. Each branch
can solve its equations at exactly that dimension.
-/

set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace Holant.Oracle.Chart.Weyl.Table

variable {X A K' : Type} {K D : X → Type} [∀ x, Field (K x)] [∀ x, Fintype (D x)]
  {d : ℕ} {enc : X → Word} {e : Index K}
  {key : X → A} (h : Known false (fun _ => True) enc key)
  {u : ∀ x, Table d (D x) (K x)}

include h in
theorem Window.glue (branches : ∀ b : A, Window (fun x : {x // key x = b} => enc x.val)
    (e.pull Subtype.val) (D := fun x => D x.val) (fun x => u x.val)) : Window enc e u where
  tag := by
    intro Y code t ht out done
    apply h t ht out
    intro b
    exact (branches b).tag (fun y : {y // key (t y) = b} => ⟨t y.val,y.property⟩)
      (ht.pullback Subtype.val) _ (fun z => (done z).pullback
        (fun p : {r : {y // key (t y) = b} // (u (t r.val)).tag = z} => ⟨p.val.val,p.property⟩))
  width := h.casesOn fun b => (branches b).width
  matrix := by
    intro Y code t v z ht hv hz
    have f (b : A) := (branches b).matrix
      (fun y : {y // key (t y) = b} => ⟨t y.val,y.property⟩)
      (fun y => v y.val) (fun y => z y.val) (ht.pullback Subtype.val)
      (hv.pullback Subtype.val) (hz.pullback Subtype.val)
    exact ⟨h t ht _ (fun b => (f b).1),h t ht _ (fun b => (f b).2)⟩
  letter := by
    intro Y code t s z a q ht hs hz ha hq
    have f (b : A) := (branches b).letter
      (fun y : {y // key (t y) = b} => ⟨t y.val,y.property⟩)
      (fun y => s y.val) (fun y => z y.val) (fun y => a y.val) (fun y => q y.val)
      (ht.pullback Subtype.val) (hs.pullback Subtype.val) (hz.pullback Subtype.val)
      (ha.pullback Subtype.val) (hq.read Subtype.val (.identity _))
    exact ⟨h t ht _ (fun b => (f b).1),h t ht _ (fun b => (f b).2)⟩

include h in
theorem Window.find (p : ∀ x, Table d (D x) (K x) → Prop)
    (branches : ∀ b : A, ∃ v : ∀ x : {x // key x = b}, Table d (D x.val) (K x.val),
      Window (fun x => enc x.val) (e.pull Subtype.val) (D := fun x => D x.val) v ∧
        ∀ x, p x.val (v x)) :
    ∃ v : ∀ x, Table d (D x) (K x), Window enc e v ∧ ∀ x, p x (v x) := by
  choose v hv hp using branches
  let T := fun x => v (key x) ⟨x,rfl⟩
  refine ⟨T,Window.glue h ?_,fun x => hp _ ⟨x,rfl⟩⟩
  intro b
  have eq : (fun x : {x // key x = b} => T x.val) = v b := by
    funext x
    rcases x with ⟨x,rfl⟩
    rfl
  rw [eq]
  exact hv b

end Holant.Oracle.Chart.Weyl.Table
