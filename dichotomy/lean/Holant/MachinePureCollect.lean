import Holant.MachinePureProjective

/-!
# The physical equality for a product of selected resolutions

Collecting the individual line registers requires only port permutations
and the tensor operation. The result can be tested directly against a
marginal, even when some other slots have no registration.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Assembly
open Matrix Channel Cook.Directed Change Conditional

variable {C D I : Type} [Fintype I] [DecidableEq I] {B : I → Type}
  (P : ∀ i, Placement C D (B i)) (s : Finset I)

def forget (s : Finset I) : (↥(Finset.univ : Finset s)) ≃ s where
  toFun z := z.val
  invFun i := ⟨i,Finset.mem_univ i⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype I] in
theorem restricted :
    Placement.Order (space P s) (arena (fun i : s => P i)) (Equiv.refl _) :=
  ⟨fun _ => Equiv.sigmaCongr (forget s) (fun _ => Equiv.refl _),fun _ _ => rfl⟩

variable [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {base : Cook.Directed.Bundle C} {S : Set (Gate base D)}
  [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)] [∀ i, DecidableEq (B i)]
  {G : s → Type} [∀ i, Fintype (G i)] [∀ i, AddCommGroup (G i)]
  (T : ∀ i : s, Projective (B i) (G i))

omit [Fintype I] in
theorem batched (H : Physical S)
    (hg : ∀ i : s, ((Physical.matrices (P i)).pair (Physical.matrices (P i))).Allows S
      (Register.control (T i).lineProjector (T i).lineProjector)) :
    ((Physical.matrices (space P s)).pair (Physical.matrices (space P s))).Allows S
      (Register.control (Projective.batch T).lineProjector (Projective.batch T).lineProjector) := by
  have A : Placement.Order (Physical.matrices (space P s))
      (arena (fun i : s => Physical.matrices (P i))) (zip (fun i : s => B i) (fun i : s => B i)) := by
    have h := restricted P s
    have k := restricted (fun i => (P i).dual) s
    exact (h.parallel k).seq
      (arena_pair (fun i : s => P i) (fun i : s => (P i).dual))
  rw [Projective.batch_copy]
  exact (A.parallel A).move (copied_family H hg)

theorem tested (H : Physical S)
    (hg : ∀ i : s, ((Physical.matrices (P i)).pair (Physical.matrices (P i))).Allows S
      (Register.control (T i).lineProjector (T i).lineProjector))
    {f : Config B → ℂ} (hf : Available P S f) :
    (Projective.batch T).DensityTest (reduced f (Change.Bundle.view B s)) :=
  H.density_test _ (batched P s T H hg) ((view P s).marginal hf)

end Holant.Pauli.Assembly
