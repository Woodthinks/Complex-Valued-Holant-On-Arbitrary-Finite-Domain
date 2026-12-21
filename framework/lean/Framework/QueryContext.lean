import Framework.ParallelDiagram
import Framework.SampleWords

/-! Evaluation of a diagram with ordered marked slots is a linear functional on a symmetric layer. The formula works for open as well as closed outputs. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Query
open Interpolation

variable {D A ι : Type} [Fintype D] [DecidableEq D] [Fintype ι] [DecidableEq ι]
variable {F : Alphabet D} {n : ℕ}

abbrev Context (F : Alphabet D) (ι : Type) (n : ℕ) (A : Type) :=
  Diagram F ((Fin n × (ι × Bool)) ⊕ A)

def indices (z : Fin n × (ι × Bool) → D) : Fin n → (ι → D) × (ι → D) :=
  fun i => (fun j => z (i,j,false),fun j => z (i,j,true))

def result (C : Context F ι n A) (M : Mat (ι → D)) (x : A → D) :=
  ∑ z : Fin n × (ι × Bool) → D, C.eval (Sum.elim z x) * ∏ i,
    M (fun j => z (i,j,false)) (fun j => z (i,j,true))

def reader (C : Context F ι n A) (x : A → D) :
    Module.Dual ℂ ((Fin n → (ι → D) × (ι → D)) → ℂ) :=
  ∑ z : Fin n × (ι × Bool) → D, C.eval (Sum.elim z x) • LinearMap.proj (indices z)

theorem read (C : Context F ι n A) (M : Mat (ι → D)) (x : A → D) :
    reader C x (power n (tab M))=result C M x := by
  rw [reader,LinearMap.sum_apply]
  exact Finset.sum_congr rfl (fun z _ => rfl)

theorem diagram (C : Context F ι n A) (G : Cut.Open F ι) (x : A → D) :
    (fill n G C).eval x=result C (Cut.transfer G) x := by
  rw [fill_eval,result]
  refine Finset.sum_congr rfl fun z _ => congrArg (_*·) (Finset.prod_congr rfl fun i _ => ?_)
  refine congrArg G.eval ?_
  funext a
  rcases a with ⟨i,_|_⟩ <;> rfl

end Holant.Framework.Query
