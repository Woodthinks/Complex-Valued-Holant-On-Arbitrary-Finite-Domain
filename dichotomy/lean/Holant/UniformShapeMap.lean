import Holant.UniformShape
import Holant.MachineClosed

/-! Relabelling by arity preserves the ordered incidences. An arbitrary
input still assigns a separate local function to each vertex, including
vertices of the same arity. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Modular.UniformResidue
open Channel.Filtration

variable {D : Type} {F : Alphabet D} {k : ℕ}
  (G : Instance F) (bound : ∀ v, F.degree (G.graph.label v) ≤ k)

def reshape : Instance (shape D k) where
  vertices := G.vertices
  edges := G.edges
  graph := {
    label := fun v => some ⟨F.degree (G.graph.label v), Nat.lt_succ_of_le (bound v)⟩
    pin := G.graph.pin
  }

theorem reshape_vertices : (reshape G bound).vertices = G.vertices := rfl

theorem reshape_edges : (reshape G bound).edges = G.edges := rfl

theorem reshape_degree (v : Fin G.vertices) :
    (shape D k).degree ((reshape G bound).graph.label v) = F.degree (G.graph.label v) := rfl

def portEquiv (v : Fin G.vertices) : ports (reshape G bound) v ≃ ports G v :=
  Equiv.refl _

def slotEquiv : (Σ v, ports (reshape G bound) v) ≃ (Σ v, ports G v) :=
  Equiv.sigmaCongrRight (portEquiv G bound)

theorem reshape_pin : (reshape G bound).graph.pin = G.graph.pin := rfl

theorem reshape_ends : Many.ends (reshape G bound) = Many.ends G := rfl

theorem reshape_incidence (t : Σ v, ports (reshape G bound) v) :
    Many.ends (reshape G bound) t = Many.ends G (slotEquiv G bound t) := rfl

def inputsEquiv (K : Type) :
    Physical.Input K D (ports G) ≃ Physical.Input K D (ports (reshape G bound)) :=
  Equiv.refl _

variable {K : Type} (f : Physical.Input K D (ports G))

theorem inputsEquiv_apply (v : Fin G.vertices) (a : ports (reshape G bound) v → D) :
    inputsEquiv G bound K f v a = f v (a ∘ (portEquiv G bound v).symm) := rfl

variable [Field K]

theorem pack_reshape :
    Physical.pack (Many.ends (reshape G bound)) (inputsEquiv G bound K f) =
      Physical.pack (Many.ends G) f := rfl

variable [Fintype D]

theorem contract_reshape :
    Packed.contract (Physical.pack (Many.ends (reshape G bound)) (inputsEquiv G bound K f)) =
      Packed.contract (Physical.pack (Many.ends G) f) := rfl

theorem contract_reshape_sum :
    Packed.contract (Physical.pack (Many.ends (reshape G bound)) (inputsEquiv G bound K f)) =
      ∑ x : Fin G.edges → D, ∏ v, f v (G.graph.port x Empty.elim v) := by
  rw [pack_reshape]
  unfold Packed.contract Physical.pack
  refine Finset.sum_congr rfl fun x _ => ?_
  refine Finset.prod_congr rfl fun v _ => ?_
  apply congrArg
  funext i
  change x ((Equiv.sumEmpty _ _) (G.graph.pin ⟨v,i⟩)).1 =
    Sum.elim (fun p : Fin G.edges × Bool => x p.1) Empty.elim (G.graph.pin ⟨v,i⟩)
  rcases G.graph.pin ⟨v,i⟩ with p | b
  · rfl
  · exact b.elim

variable [DecidableEq D]

theorem contract_reshape_network (T : Integral.Model F) (ρ : AdjoinRoot T.poly →+* K) :
    Packed.contract (Physical.pack (Many.ends (reshape G bound))
      (inputsEquiv G bound K (entries T ρ G))) = network T ρ G :=
  contract_input T ρ G

theorem contract_reshape_partition :
    Packed.contract (Physical.pack (Many.ends (reshape G bound))
      (inputsEquiv G bound ℂ (fun v => F.table (G.graph.label v)))) = partition G :=
  contract_reshape_sum G bound (fun v => F.table (G.graph.label v))

end Holant.Oracle.Modular.UniformResidue
