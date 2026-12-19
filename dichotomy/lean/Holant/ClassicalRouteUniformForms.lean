import Holant.ClassicalRouteComponentForms

/-! A menu independent of the number of components or actual slots
simultaneously covers all unregistered pure transfers in a fitted scan. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section

namespace Holant.Pauli.Sites.Selection

open Matrix Holant.Channel Holant.Cook.Directed Holant.Channel.Filtration.Local Gauge
open Slot.Toral Unregistered
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection} {A : W.Diagonal r}
  {f : ∀ v, Change.Config (Local I (fun _ => D) v) → ℂ}

omit [DecidableEq D] in
private theorem frame_component_cast {hr : W.Recurrent f}
    (F : ∀ c : Component hr, ∀ x : {x : W.Unregistered f // component hr x = c}, Rot (SpaceAt x.val.val))
    (x : W.Unregistered f) {c : Component hr} (h : component hr x = c) :
    F (component hr x) ⟨x,rfl⟩ = F c ⟨x,h⟩ := by cases h; rfl

theorem uniform_route_forms (H : Pauli.Physical S) (w t : ∀ v, Directions (r.localDirections v))
    (ha : W.Dual r A) (hf : W.Flat (r.updated w t)) (hr : W.Recurrent (r.updated w t))
    {e : ℕ} (he : 0 < e) (hp : W.Period (r.updated w t) e) {M : FiniteForm.Menu}
    (hm : ∀ (Y : Type) [Fintype Y] [DecidableEq Y] [Nonempty Y], Fintype.card Y ≤ Fintype.card D →
      FiniteForm.ProjectiveCover M Y e) :
    ∃ F : ∀ x : W.Unregistered (r.updated w t), Rot (SpaceAt x.val),
      (∀ x, FiniteForm.Preserves (tag A x.val) (F x).val) ∧
      ∀ (x y : W.Unregistered (r.updated w t)) (T : Matrix (SpaceAt x.val) (SpaceAt y.val) ℂ),
        W.Travel (r.updated w t) x.val y.val T → ∃ c : ℂ,c ≠ 0 ∧
          ∀ u v, (c • ((F x).val * routeFrame A T * (F y).valᴴ)) u v ∈ M.values := by
  let p := fun c : Component hr => fun x : {x : W.Unregistered (r.updated w t) // component hr x = c} => x.val
  have hReach (c : Component hr) (x : {x : W.Unregistered (r.updated w t) // component hr x = c}) :
      ∃ T, W.Travel (r.updated w t) c.out.val (p c x).val T :=
    Quotient.exact ((Quotient.out_eq c).trans x.property.symm)
  have hMenu (x : W.Unregistered (r.updated w t)) := hm (SpaceAt x.val)
    ((W.item x.val.1).L.slot_le x.val.2.1 x.val.2.2)
  choose F hF eF using (fun c : Component hr => component_forms H w t ha hf hr he hp c.out (p c)
    (hReach c) (hMenu c.out))
  refine ⟨fun x => F (component hr x) ⟨x,rfl⟩,fun x => hF _ ⟨x,rfl⟩,fun x y T hT => ?_⟩
  have eq : component hr y = component hr x :=
    (Quotient.sound (s := componentSetoid hr) ⟨T,hT⟩).symm
  change ∃ c : ℂ,c ≠ 0 ∧ ∀ u v, (c • ((F (component hr x) ⟨x,rfl⟩).val * routeFrame A T *
    (F (component hr y) ⟨y,rfl⟩).valᴴ)) u v ∈ M.values
  rw [frame_component_cast F y eq]
  exact eF (component hr x) ⟨x,rfl⟩ ⟨y,eq⟩ T hT

end Holant.Pauli.Sites.Selection
