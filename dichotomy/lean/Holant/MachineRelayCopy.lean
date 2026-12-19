import Holant.MachineRelaySearch
import Holant.MachineCutMany

/-!
# Recovering a copy tensor from the propagated labels

The algorithm sums over individual candidate labels. It never has
to guess an ordering of all projective operators at once.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Holant.Oracle.Propagation
open Chart
open scoped Classical Kronecker

variable {X : Type} {enc : X → Word} {V K : X → Type} {e : Index V} {r : Index K}
  {D : Type} [Fintype D] [∀ x, Field (K x)]
  [∀ x, Fintype (V x)] [∀ x, Fintype (K x)]
  {seed : ∀ x, V x → Prop} {step : ∀ x, V x → V x → Prop}
  {initial : ∀ x, V x × Matrix D D (K x) → Prop}
  {edge : ∀ x, V x × Matrix D D (K x) → V x × Matrix D D (K x) → Prop}
  {good : ∀ x, V x → Matrix D D (K x) → Prop}
  (s : Search enc e r initial edge)
  (l : ∀ x, Lift (seed x) (step x) (initial x) (edge x) (good x))

include s l in
theorem Search.copy {i : ∀ x, V x} (hi : e.Item false (fun _ => True) enc i)
    {I : X → Type} [∀ x, Fintype (I x)] {P : ∀ x, I x → Matrix D D (K x)}
    (hp : ∀ x, Function.Injective (P x))
    (p : ∀ x M, closure (seed x) (step x) (i x) ∧ good x (i x) M ↔ M ∈ Set.range (P x)) :
    MatRead enc r (fun x => Cut.copy (P x)) := by
  let d := MatRead.array D D r
  have hd : Counts enc d.length := Index.columns_clock s.ring.clock (D × D)
  have h := d.origin (enc := enc) (ε := false) (ok := fun _ => True)
  have hm : MatRead (d.inspect enc) (r.pull Sigma.fst) (fun t => t.2) :=
    (MatRead.item (s.ring.read _ h)).mp d.element
  have hr : Tests (d.inspect enc) (fun t => t.2 ∈ Set.range (P t.1)) :=
    (s.label l Sigma.fst _ _ h (hi.read _ h) hm).iff (fun t => p t.1 t.2)
  let g := s.ring.read _ h
  intro a b
  let f := fun x (M : Matrix D D (K x)) =>
    if M ∈ Set.range (P x) then M a.1 b.1 * M a.2 b.2 else 0
  apply (s.ring.sum (d := d) (f := f) hd
    (Index.Item.choose hr (g.mul (hm a.1 b.1) (hm a.2 b.2)) g.zero)).cong
  intro x
  change (∑ M, f x M) = (∑ j, (P x j) ⊗ₖ (P x j)) a b
  rw [Matrix.sum_apply]
  symm
  apply Fintype.sum_of_injective _ (hp x)
  · intro M hM
    simp only [f,ite_eq_right hM]
  intro j
  have he : P x j ∈ Set.range (P x) := ⟨j,rfl⟩
  simp only [f,ite_eq_left he,Matrix.kroneckerMap_apply]

end Holant.Oracle.Propagation
