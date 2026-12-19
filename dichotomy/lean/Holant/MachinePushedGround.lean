import Holant.MachineStack
import Holant.MachineCutMany

/-!
# Two successive push computations over finite fields

A trace projector supplied by a geometric certificate need not have
entries specified in the input field. The descent theorem proves that
these entries are automatically defined there. The algorithm computes
the projector by solving the trace equations, then uses its stacked
form as a new physical ket.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart
open Matrix
variable {A B C k : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Field k]

theorem Supported.full (F : Matrix (A × B) C k) :
    Supported F 1 = Pushed F := by
  funext D
  simp [Supported]

variable {X : Type} [Fintype C]
  {K Ω : X → Type} [∀ x, Field (K x)] [∀ x, Field (Ω x)] [∀ x, Algebra (K x) (Ω x)]
  {enc : X → Word} {e : Index K}

theorem Pushed.projector (g : e.RingOps false (fun _ => True) enc)
    {F : ∀ x, Matrix (A × B) C (K x)} (hF : MatRead enc e F)
    {Q : ∀ x, Matrix (A × A) (A × A) (Ω x)}
    (hQ : ∀ x, Projection (Pushed ((F x).map (algebraMap (K x) (Ω x)))) (Q x)) :
    ∃ W : ∀ x, Matrix (A × A) (A × A) (K x), MatRead enc e W ∧
      (∀ x, Projection (Pushed (F x)) (W x)) ∧
      (∀ x, (W x).map (algebraMap (K x) (Ω x)) = Q x) := by
  have r (x : X) : ∃ W, Projection (Pushed (F x)) W ∧
      W.map (algebraMap (K x) (Ω x)) = Q x := by
    rw [← Supported.full]
    apply Projection.descend
    rw [Matrix.map_one _ (map_zero _) (map_one _),Supported.full]
    exact hQ x
  choose W hw h using r
  exact ⟨W,Projection.compute g (Pushed.known g hF) hw,hw,h⟩

variable {H : Type} [Fintype H] [DecidableEq H]

theorem Stack.compute (g : e.RingOps false (fun _ => True) enc)
    {F : ∀ x, Matrix ((A × H) × B) C (K x)} (hF : MatRead enc e F)
    {Q : ∀ x, Matrix ((A × H) × (A × H)) ((A × H) × (A × H)) (Ω x)}
    (hQ : ∀ x, Projection (Pushed ((F x).map (algebraMap (K x) (Ω x)))) (Q x)) :
    ∃ W : ∀ x, Matrix (Doubled A H) (Doubled A H) (K x), MatRead enc e W ∧
      ∀ x, (W x).map (algebraMap (K x) (Ω x)) = stack (Q x) := by
  obtain ⟨V,hv,_,z⟩ := Pushed.projector g hF hQ
  exact ⟨_,readable hv,fun x => by rw [map,z]⟩

end Holant.Oracle.Chart
