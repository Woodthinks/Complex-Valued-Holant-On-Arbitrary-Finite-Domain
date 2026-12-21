import Framework.Generation
import Holant.Regular

/-! The levelwise polynomial hull of a projective system is itself a projective system. Its universal property controls simultaneous enlargement at all arities. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Systems
open Interpolation

variable {D : Type} [Fintype D] [DecidableEq D]

def completion (C : System D) : System D where
  val B _ := hull (C.val B)
  property := by
    constructor
    · exact fun _ _ => subset_hull _ (C.property.zero _)
    · exact subset_hull _ C.property.one
    · exact subset_hull _ C.property.wire
    · intro B _ f c h
      exact hull_substitution (f := fun x => c • x)
        (fun i => (Regular.const c).mul (Regular.var i))
        (fun _ u => subset_hull _ (C.property.scale _ u)) h
    · intro A B _ _ e f h
      exact hull_substitution (f := fun g x => g (x ∘ e)) (fun _ => Regular.var _)
        (fun _ u => subset_hull _ (C.property.rename e u)) h
    · intro A B _ _ f g u v
      refine hull_substitution (f := fun x => product x g)
        (fun i => (Regular.var _).mul (Regular.const _)) ?_ u
      intro x h
      exact hull_substitution (f := product x)
        (fun _ => (Regular.const _).mul (Regular.var _))
        (fun _ k => subset_hull _ (C.property.times h k)) v
    intro B _ f h
    exact hull_substitution (f := contract) (fun _ => Regular.sum fun _ => Regular.var _)
      (fun _ k => subset_hull _ (C.property.close k)) h

theorem extensive (C : System D) : C≤completion C := fun _ _ => subset_hull _

theorem stable (C : System D) : completion (completion C)=completion C := by
  apply Subtype.ext
  funext B _
  exact hull_idem _

theorem extension {C E : System D} : completion C≤completion E ↔ C≤completion E := by
  constructor
  · exact fun h => le_trans (extensive C) h
  intro h A i
  have k : C.val A ⊆ hull (E.val A) := h A i
  change hull _ ⊆ hull _
  exact (hull_mono k).trans (hull_idem _).subset

theorem preserved {C E : System D} (a : C≤E) (b : E≤completion C) :
    completion C=completion E :=
  le_antisymm (extension.mpr (a.trans (extensive E))) (extension.mpr b)

theorem language {F G : Alphabet D} :
    completion (actual F)≤completion (actual G) ↔
      ∀ i, F.entry i ∈ (completion (actual G)).val (Fin (F.arity i)) :=
  extension.trans (contains _ _)

theorem enlarge {F G : Alphabet D}
    (u : ∀ i, F.entry i ∈ (actual G).val (Fin (F.arity i)))
    (v : ∀ j, G.entry j ∈ (completion (actual F)).val (Fin (G.arity j))) :
    completion (actual F)=completion (actual G) :=
  preserved ((contains _ _).mpr u) ((contains _ _).mpr v)

end Holant.Framework.Systems
