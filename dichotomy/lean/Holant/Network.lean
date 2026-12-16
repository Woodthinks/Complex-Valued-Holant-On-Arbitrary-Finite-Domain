import Mathlib.Algebra.Algebra.Rat
import Mathlib.Basic.Complex.Basic
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic

/-! The incidence model in Section 1. Each internal edge has exactly two slots.
    Vertices are labelled and their ports are ordered. An equality vertex allows
    bare wires, including a bare loop. Edge states and weights are independent. -/
set_option autoImplicit false

namespace Holant

/-- A finite list of algebraic complex-valued signatures on the state type D. -/
structure Alphabet (D : Type) where
  count : ℕ
  arity : Fin count → ℕ
  entry : (i : Fin count) → (Fin (arity i) → D) → ℂ
  algebraic : ∀ i x, IsAlgebraic ℚ (entry i x)

namespace Alphabet
variable {D : Type} (F : Alphabet D)

abbrev Label := Option (Fin F.count)

def degree : F.Label → ℕ
  | none => 2
  | some i => F.arity i

noncomputable def table [DecidableEq D] :
    (i : F.Label) → (Fin (F.degree i) → D) → ℂ
  | none, x => if x (0 : Fin 2) = x (1 : Fin 2) then 1 else 0
  | some i, x => F.entry i x

end Alphabet

/-- B indexes individual open ends. The bijection enforces the Holant occurrence
    condition even when two ends of an edge occur at the same vertex. -/
structure Wiring {I : Type} (r : I → ℕ) (V E B : Type) where
  label : V → I
  pin : (Σ v, Fin (r (label v))) ≃ (E × Bool) ⊕ B

namespace Wiring
variable {I V E B D : Type} {r : I → ℕ} (G : Wiring r V E B)

def port (u : E → D) (x : B → D) (v : V) (j : Fin (r (G.label v))) : D :=
  Sum.elim (fun p => u p.1) x (G.pin ⟨v,j⟩)

theorem handshake [Fintype V] [Fintype E] [Fintype B] :
    ∑ v, r (G.label v) = Fintype.card E * 2 + Fintype.card B := by
  simpa [Fintype.card_sigma, Fintype.card_sum, Fintype.card_prod] using
    Fintype.card_congr G.pin

theorem even_boundary [Fintype V] [Fintype E] [Fintype B]
    (h : ∀ v, Even (r (G.label v))) : Even (Fintype.card B) := by
  have e : Even (∑ v, r (G.label v)) := Finset.even_sum _ (fun v _ => h v)
  rw [G.handshake] at e
  obtain ⟨k,hk⟩ := e
  exact ⟨k - Fintype.card E, by omega⟩

section
variable [Fintype V] [Fintype E] [DecidableEq E] [Fintype D]
variable {R : Type} [CommSemiring R] (f : (i : I) → (Fin (r i) → D) → R)

def term (u : E → D) (x : B → D) : R :=
  ∏ v, f (G.label v) (G.port u x v)

def eval (x : B → D) : R := ∑ u : E → D, G.term f u x

/-- Relabel internal edges and vertices, preserving the ordered ports. -/
def rename {V' E' : Type} (a : V' ≃ V) (b : E ≃ E') : Wiring r V' E' B where
  label := G.label ∘ a
  pin := (Equiv.sigmaCongrLeft (β := fun v => Fin (r (G.label v))) a).trans
    (G.pin.trans (Equiv.sumCongr (b.prodCongr (Equiv.refl Bool)) (Equiv.refl B)))

theorem eval_rename {V' E' : Type} [Fintype V'] [Fintype E'] [DecidableEq E']
    (a : V' ≃ V) (b : E ≃ E') (x : B → D) :
    (G.rename a b).eval f x = G.eval f x := by
  apply Fintype.sum_equiv (b.symm.arrowCongr (Equiv.refl D))
  intro u
  apply Fintype.prod_equiv a
  intro v
  change f (G.label (a v)) _ = f (G.label (a v)) _
  apply congrArg
  funext j
  change Sum.elim (fun p : E' × Bool => u p.1) x
    (Sum.map (Prod.map b id) id (G.pin ⟨a v,j⟩)) =
    Sum.elim (fun p : E × Bool => u (b p.1)) x (G.pin ⟨a v,j⟩)
  cases G.pin ⟨a v,j⟩ <;> rfl

end
end Wiring

/-- Small instance type with canonical finite names. -/
structure Diagram {D : Type} (F : Alphabet D) (B : Type) where
  vertices : ℕ
  edges : ℕ
  graph : Wiring F.degree (Fin vertices) (Fin edges) B

abbrev Instance {D : Type} (F : Alphabet D) := Diagram F Empty
abbrev Port := Bool × Bool
abbrev Gadget {D : Type} (F : Alphabet D) := Diagram F Port

namespace Diagram
variable {D B : Type} {F : Alphabet D}

noncomputable def ofWiring {V E : Type} [Fintype V] [Fintype E]
    (G : Wiring F.degree V E B) : Diagram F B :=
  ⟨Fintype.card V, Fintype.card E, G.rename (Fintype.equivFin V).symm (Fintype.equivFin E)⟩

def size (g : Diagram F B) : ℕ := g.vertices + g.edges

variable [Fintype D] [DecidableEq D]

noncomputable def eval (g : Diagram F B) (x : B → D) : ℂ :=
  g.graph.eval F.table x

theorem eval_ofWiring {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Wiring F.degree V E B) (x : B → D) :
    (ofWiring G).eval x = G.eval F.table x :=
  G.eval_rename F.table _ _ x

end Diagram

noncomputable def partition {D : Type} [Fintype D] [DecidableEq D]
    {F : Alphabet D} (G : Instance F) : ℂ := G.eval Empty.elim

end Holant
