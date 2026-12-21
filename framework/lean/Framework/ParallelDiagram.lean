import Framework.GluingFamily

/-! Equal diagrams in every marked position specialize the construction for independent blocks. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Query
open Glue

variable {D B A : Type} {F : Alphabet D} (n : ℕ) (G : Diagram F B)

abbrev parallel := gather (fun _ : Fin n => G)

theorem size : (parallel n G).vertices=n*G.vertices ∧ (parallel n G).edges=n*G.edges := by
  simpa using gather_size (fun _ : Fin n => G)

variable [Fintype D] [DecidableEq D]

theorem parallel_eval (x : Fin n × B → D) :
    (parallel n G).eval x=∏ i, G.eval (fun b => x (i,b)) :=
  gather_eval (fun _ => G) x

variable [Fintype B] (C : Diagram F ((Fin n × B) ⊕ A))

abbrev fill := install (fun _ : Fin n => G) C

omit [Fintype D] [DecidableEq D] in
theorem fill_size : (fill n G C).vertices=C.vertices+n*G.vertices := by
  change (join C (rename (parallel n G) (Equiv.sumEmpty _ Empty).symm)).vertices=_
  rw [vertices]
  exact congrArg (C.vertices+·) (size n G).1

theorem fill_eval [DecidableEq B] (x : A → D) :
    (fill n G C).eval x=∑ z : Fin n × B → D,
      C.eval (Sum.elim z x) * ∏ i, G.eval (fun b => z (i,b)) :=
  install_eval (fun _ => G) C x

end Holant.Framework.Query
