import Holant.MachineChartTest
import Holant.MachineChartDegree
import Holant.MachineFieldExtension

/-!
# Uniform extraction of chart witnesses

Finite systems can be tested and solved on the machine field itself
or after passing to any sufficiently divisible extension degree.
A witness requires no external choice of a basis or a phase.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart

variable {X Y A B J : Type} {K L : X → Type} {enc : X → Word} {code : Y → Word}
variable {e : Index K} {f : Index L} {a : ∀ x, A → K x}

theorem Read.read (h : Read enc e a) (r : Y → X) (hr : Computes code (fun y => enc (r y))) :
    Read code (e.pull r) (fun y => a (r y)) := fun i => (h i).read _ hr

variable [Fintype B] [Fintype J]

namespace System
section Test
variable [∀ x, CommRing (K x)] (E : System A B J)
  (g : e.RingOps false (fun _ => True) enc) (ha : Read enc e a)
include g ha

theorem feasible : Tests enc (fun x => ∃ v : B → K x, E.Holds (a x) v) := by
  apply (e.columns B).existsSome _ (Index.columns_clock g.clock B)
  intro Y code r v hr hv
  exact E.test (g.read r hr) (ha.read _ hr) ((Index.columns_item (g.clock.read r hr) v).mp hv)

theorem select (h : ∀ x, ∃ v : B → K x, E.Holds (a x) v) :
    ∃ v : ∀ x, B → K x, Read enc e v ∧ ∀ x, E.Holds (a x) (v x) := by
  let d := e.columns B
  have hr := d.origin (ε := false) (ok := fun _ => True) (enc := enc)
  have hv : Read (d.inspect enc) (e.pull Sigma.fst) (fun y => y.2) :=
    (Index.columns_item (e := e.pull Sigma.fst) (B := B)
      (g.clock.read Sigma.fst hr) (fun y => y.2)).mp d.element
  obtain ⟨v,hv',r⟩ := d.witness (fun x v => E.Holds (a x) v)
    (Index.columns_clock g.clock B) (E.test (g.read _ hr) (ha.read _ hr) hv) h
  exact ⟨v,(Index.columns_item g.clock v).mp hv',r⟩

end Test

variable [∀ x, Field (K x)] [∀ x, Field (L x)] [∀ x, Algebra (K x) (L x)] [∀ x, Fintype (L x)]
variable {Ω : X → Type} [∀ x, Field (Ω x)] [∀ x, Algebra (K x) (Ω x)]
variable {E : System A B J} {n : ℕ}

theorem Sufficient.select (d : E.Sufficient K Ω n) (g : Extension.Indexed enc e f)
    (hd : ∀ x, n ∣ Module.finrank (K x) (L x)) (ha : Read enc e a)
    (h : ∀ x, ∃ v : B → Ω x, E.Holds (algebraMap (K x) (Ω x) ∘ a x) v) :
    ∃ v : ∀ x, B → L x, Read enc f v ∧
      ∀ x, E.Holds (algebraMap (K x) (L x) ∘ a x) (v x) := by
  exact E.select g.field (a := fun x => algebraMap (K x) (L x) ∘ a x)
    (fun j => g.embed id _ (.identity _) (ha j)) (fun x => d x _ (h x) _ (hd x))

end System
end Holant.Oracle.Chart
