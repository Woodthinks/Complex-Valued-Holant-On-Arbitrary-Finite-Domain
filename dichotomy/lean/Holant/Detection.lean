import Holant.Delta
import Holant.Replicas
import Holant.Criterion

/-! A linear test on the span of actual six-copy diagrams. The same graph
is used in every replica. This proof permits arbitrary boundary sizes. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Detection
open Holant.Directed

variable {D X Y Z : Type} [Fintype D] [DecidableEq D] {a b c : ℕ}
variable (T : Four D) (u : X ≃ (Fin a → D)) (v : Y ≃ (Fin b → D)) (w : Z ≃ (Fin c → D))

def join (p : X × Y × Z) : Ends a b c → D :=
  Sum.elim (u p.1) (Sum.elim (v p.2.1) (w p.2.2))

def enlarged (g : Test a b c) : Delta.Mixed (X × Y × Z) :=
  fun i j k l m n => g.graph.eval (Wiring.six (weight T))
    (Wiring.bundle (join u v w i) (join u v w j) (join u v w k)
      (join u v w l) (join u v w m) (join u v w n))

theorem synchronized (g : Test a b c) :
    enlarged T u v w g = Delta.mixed (output g T u v w) :=
  g.graph.eval_six_pullback (weight T) (join u v w)

def space := Submodule.span ℂ (Set.range (enlarged T u v w))

theorem span_eq : space T u v w =
    Submodule.span ℂ (Delta.mixed '' (Set.range (fun g => output g T u v w))) := by
  rw [← Set.range_comp]
  have e : enlarged T u v w = Delta.mixed ∘ (fun g => output g T u v w) :=
    funext (synchronized T u v w)
  unfold space
  rw [e]

variable [Fintype X] [Fintype Y] [Fintype Z]

theorem fixed_boundary :
    (∀ g, Marginal.Pass (output g T u v w)) ↔
    ∀ y z y' z', space T u v w ≤ LinearMap.ker (Delta.entry y z y' z') := by
  simp only [span_eq]
  rw [← Delta.span_test]
  exact ⟨fun h _ ⟨g,hg⟩ => hg ▸ h g, fun h g => h _ ⟨g,rfl⟩⟩

/-- All directed splits can be tested linearly on the enlarged alphabet. -/
def LinearTest (S : Four D) : Prop :=
  ∀ (a b c : ℕ) (X Y Z : Type) [Fintype X] [Fintype Y] [Fintype Z]
    (u : X ≃ (Fin a → D)) (v : Y ≃ (Fin b → D)) (w : Z ≃ (Fin c → D))
    (y : Y) (z : Z) (y' : Y) (z' : Z),
    space S u v w ≤ LinearMap.ker (Delta.entry y z y' z')

theorem ordinary_iff : Ordinary T ↔ LinearTest T := by
  constructor
  · intro h i j k A B C _ _ _ p q r
    exact (fixed_boundary T p q r).mp (fun g => h i j k g A B C p q r)
  · intro h i j k g A B C _ _ _ p q r
    exact (fixed_boundary T p q r).mpr (h i j k A B C p q r) g

theorem passes_iff (F : Alphabet D) : Passes F ↔
    ∀ (G : Gadget F) (U : Four D), U ∈ closure (Gauge.orbit G.eval) →
      Balanced U → U ≠ 0 → LinearTest U := by
  simp only [Passes, PassesBase, ordinary_iff]

end Holant.Detection
