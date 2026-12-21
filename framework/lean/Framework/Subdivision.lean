import Framework.SilentVertices

/-! Subdivide every edge, including loops, by a fresh identity vertex. Consecutive ends of the old edge get distinct edge names even if both were incident to the same vertex. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Plans


variable {D V E : Type} (F : Alphabet D) {l : V → F.Label}

def pair (X : Type) : X ⊕ X ≃ X × Bool where
  toFun := Sum.elim (fun x => (x,false)) (fun y => (y,true))
  invFun := fun u => bif u.2 then .inr u.1 else .inl u.1
  left_inv := by rintro (x|x) <;> rfl
  right_inv := by rintro ⟨x,b⟩; cases b <;> rfl

def subdiv (E : Type) (l : V → F.Label) : V ⊕ E → F.Label := Sum.elim l (fun _ => none)

variable (p : Layout F.degree l E)

def divide : Layout F.degree (subdiv F E l) (E × Bool) :=
  (Equiv.sumSigmaDistrib (fun v => Fin (F.degree (subdiv F E l v)))).trans
    ((Equiv.sumCongr p ((Equiv.sigmaEquivProd E (Fin 2)).trans
      (Equiv.prodCongr (Equiv.refl E) finTwoEquiv))).trans (pair (E × Bool)))

theorem old_vertex (z : E × Bool → D) (v : V) (i : Fin (F.degree (l v))) :
    (wiring (divide F p)).port z Empty.elim (.inl v) i=z (p ⟨v,i⟩) := rfl

theorem new_vertex (z : E × Bool → D) (j : E) (i : Fin 2) :
    (wiring (divide F p)).port z Empty.elim (.inr j) i=z (j,finTwoEquiv i) := rfl

theorem bipartite : Colored (divide F p) (Sum.elim (fun _ => false) (fun _ => true)) := by
  rintro ⟨v,i⟩
  cases v <;> rfl

variable [DecidableEq D]

theorem identity_vertex (z : E × Bool → D) (j : E) :
    F.table ((wiring (divide F p)).label (.inr j))
      ((wiring (divide F p)).port z Empty.elim (.inr j)) =
        if z (j,false)=z (j,true) then 1 else 0 := rfl

def repeatState (y : E → D) (i : E × Bool) : D := y i.1

omit [DecidableEq D] in
theorem repeat_injective : Function.Injective (repeatState (E := E) (D := D)) := by
  intro x y h
  funext i
  exact congrFun h (i,true)

end Holant.Framework.Plans
