import Holant.MachineOptions

/-!
# Accessing a solution selected by finite control

After a finite system has been selected, each coordinate can be
read under any subsequent change of input, given its tag and index.
The full collection of indices is a dependent sum over the alternatives.
-/

set_option autoImplicit false
namespace Holant.Oracle.Chart.System
variable {X Y I : Type} {B : I → Type} {s : X → I} {L : X → Type}
  {enc : X → Word} {code : Y → Word} {f : Index L} {w : ∀ x, B (s x) → L x}

theorem Visible.read (h : Visible enc f s w) (r : Y → X)
    (hr : Computes code (fun y => enc (r y))) :
    Visible code (f.pull r) (fun y => s (r y)) (fun y => w (r y)) := by
  intro i u
  exact (h i u).read (fun y : {y // s (r y) = i} => ⟨r y.val,y.property⟩) (hr.pullback Subtype.val)

theorem Visible.entry (h : Visible enc f s w) {u : ∀ x, B (s x)}
    (hu : Known false (fun _ => True) enc (fun x => (⟨s x,u x⟩ : Sigma B))) :
    f.Item false (fun _ => True) enc (fun x => w x (u x)) := by
  apply hu.casesOn
  rintro ⟨j,v⟩
  let T := {x // (⟨s x,u x⟩ : Sigma B) = ⟨j,v⟩}
  let a : T → {x // s x = j} := fun t => ⟨t.val,(Sigma.mk.inj t.property).1⟩
  apply ((h j v).ordinal.pullback a).congr
  intro t
  have eq : ((a t).property.symm ▸ v : B (s t.val)) = u t.val :=
    eq_of_heq ((HEq.trans (eqRec_heq _ _) (Sigma.mk.inj t.property).2.symm))
  change Encoding.unary (f.slot t.val (w t.val ((a t).property.symm ▸ v))).val = _
  rw [eq]

theorem Visible.at_fixed (h : Visible enc f s w) (hs : Known false (fun _ => True) enc s)
    (v : ∀ i, B i) :
    f.Item false (fun _ => True) enc (fun x => w x (v (s x))) :=
  h.entry (hs.map (fun j => (⟨j,v j⟩ : Sigma B)))

end Holant.Oracle.Chart.System
