import Holant.MachineFiniteArray
import Holant.MachineWeylTable

/-!
# Finite control of typed Weyl entries
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Known

variable {I X : Type} {enc : X → Word} {f : X → I} {A B : I → Type}
  {a : ∀ x, A (f x)} {b : ∀ x, B (f x)}

theorem typed (h : Known false (fun _ => True) enc f) [∀ i, Fintype (A i)]
    (g : Counts enc (fun x => (Fintype.equivFin _ (a x)).val)) {d : ℕ}
    (bound : ∀ x, Fintype.card (A (f x)) ≤ d) :
    Known false (fun _ => True) enc (fun x => (⟨f x,a x⟩ : Sigma A)) := by
  have t := g.limited (a := d)
    (fun x => (Fintype.equivFin _ (a x)).isLt.le.trans (bound x))
  let get : I → ℕ → Option (Sigma A) := fun i n =>
    if h : n < Fintype.card (A i) then some ⟨i,(Fintype.equivFin _).symm ⟨n,h⟩⟩ else none
  have q : Known false (fun _ => True) enc (fun x => some (⟨f x,a x⟩ : Sigma A)) := by
    apply (h.map₂ t get).cong
    intro x
    simp only [get,dite_eq_left (Fin.isLt _)]
    exact congrArg (fun y => some (Sigma.mk (f x) y : Sigma A))
      ((Fintype.equivFin (A (f x))).symm_apply_apply _)
  exact q.determines fun _ _ eq => Option.some.inj eq

theorem together
    (h : Known false (fun _ => True) enc (fun x => (⟨f x,a x⟩ : Sigma A)))
    (g : Known false (fun _ => True) enc (fun x => (⟨f x,b x⟩ : Sigma B))) :
    Known false (fun _ => True) enc
      (fun x => (⟨f x,(a x,b x)⟩ : Σ i, A i × B i)) := by
  classical
  let combine : Sigma A → Sigma B → Option (Σ i, A i × B i) := fun x y =>
    if e : y.1 = x.1 then some ⟨x.1,(x.2,e ▸ y.2)⟩ else none
  have q : Known false (fun _ => True) enc
      (fun x => some (⟨f x,(a x,b x)⟩ : Σ i, A i × B i)) :=
    (h.map₂ g combine).cong (fun _ => by simp [combine])
  exact q.determines fun _ _ eq => Option.some.inj eq

end Holant.Oracle.Known
