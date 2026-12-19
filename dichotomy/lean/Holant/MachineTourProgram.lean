import Holant.MachineWalk
import Holant.MachineCycleValue
import Holant.MachineRoute

/-! Constructing the trace programs directly from the permutation and
a routine for one matrix entry, without a supplied list of walks. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Tour
open ClassicalSum.Cycle

variable {X : Type} {K : X → Type} {e : Index K}
variable {enc : X → Word} {n d : X → ℕ}
variable {π : ∀ x, Equiv.Perm (Fin (n x))}
variable {M : ∀ x, Fin (n x) → Matrix (Fin (d x)) (Fin (d x)) (K x)}

structure Matrices (enc : X → Word) {K : X → Type} (e : Index K)
    {n d : X → ℕ} (M : ∀ x, Fin (n x) → Matrix (Fin (d x)) (Fin (d x)) (K x)) : Prop where
  dimension : Counts enc d
  entry : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (i : ∀ y, Fin (n (r y)))
    (u v : ∀ y, Fin (d (r y))), Computes code (fun y => enc (r y)) →
    Counts code (fun y => (i y).val) → Counts code (fun y => (u y).val) →
    Counts code (fun y => (v y).val) →
    (e.pull r).Item false (fun _ => True) code (fun y => M (r y) (i y) (u y) (v y))

theorem Matrices.read {Y : Type} {code : Y → Word} (h : Matrices enc e M)
    (r : Y → X) (hr : Computes code (fun y => enc (r y))) :
    Matrices code (e.pull r) (fun y => M (r y)) where
  dimension := h.dimension.read r hr
  entry q i u v hq := h.entry (r ∘ q) i u v (hr.read _ hq)

namespace Indexed
variable (g : Indexed enc π) (h : Matrices enc e M)
include g h

theorem walkProgram {a : ∀ x, Fin (Tour.count (π x))} (ha : Counts enc (fun x => (a x).val)) :
    WalkProgram enc e (fun x => walk (π x) (M x) (a x)) where
  dimension := h.dimension
  length := g.size (a := a) ha
  entry r j u v hr hj hu hv :=
    h.entry r (fun y => flatten (π (r y)) ⟨a (r y),j y⟩) u v hr
      ((g.read r hr).position (a := fun y => a (r y)) (t := j) (ha.read _ hr) hj) hu hv

theorem walks : Walks enc e (fun x => route (π x) (M x)) where
  count := g.count.cong (fun _ => by simp [route])
  get := by
    intro Y code r i hr hi
    let j := fun y => (⟨(i y).val,by simpa [route] using (i y).isLt⟩ : Fin (Tour.count (π (r y))))
    have t := (g.read r hr).walkProgram (h.read _ hr) (a := j) hi
    have eq : (fun y => (route (π (r y)) (M (r y))).get (i y)) =
        (fun y => walk (π (r y)) (M (r y)) (j y)) := by
      funext y
      have cell {A : Type} {k : ℕ} (f : Fin k → A) (a : Fin (List.ofFn f).length) :
          (List.ofFn f).get a = f ⟨a.val,by simpa using a.isLt⟩ := by
        rw [List.get_eq_getElem,List.getElem_ofFn]
      exact cell (walk (π (r y)) (M (r y))) (i y)
    rw [eq]
    exact t

theorem solve [∀ x, Field (K x)] (b : e.RingOps false (fun _ => True) enc) :
    e.Item false (fun _ => True) enc (fun x => scalar (π x) (M x)) :=
  ((g.walks h).product b).cong (fun x => (scalar_eq (π x) (M x)).symm)

end Indexed
end Holant.Oracle.Tour
