import Framework.PortLayouts

/-! An instance over the listed signatures embeds literally into the convention with auxiliary equality vertices. The number of vertices and edges stays fixed. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Plans


variable {D V E : Type} (F : Alphabet D) (G : Wiring F.arity V E Empty)

def original : Wiring F.degree V E Empty := ⟨some ∘ G.label,G.pin⟩

variable [Fintype V] [Fintype E]

def listInstance : Instance F := Diagram.ofWiring (original F G)

theorem list_size : (listInstance F G).size=Fintype.card V+Fintype.card E := rfl

theorem list_value [DecidableEq E] [Fintype D] [DecidableEq D] :
    Holant.partition (listInstance F G)=G.eval F.entry Empty.elim :=
  Diagram.eval_ofWiring (original F G) _

end Holant.Framework.Plans
