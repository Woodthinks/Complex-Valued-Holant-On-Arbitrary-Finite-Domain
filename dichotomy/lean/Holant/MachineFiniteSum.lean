import Holant.MachineFiniteRows

/-!
# Bounded local contractions by indexed summation
-/

set_option autoImplicit false
set_option maxHeartbeats 300000
noncomputable section
namespace Holant.Oracle
variable {X : Type} {enc : X → Word} {n : X → ℕ} {m : ∀ x, Fin (n x) → ℕ}
  {A : ∀ x, Fin (n x) → Type} {r d : ℕ}
  {K : X → Type} [∀ x, Field (K x)] {e : Index K}
  [∀ x i, Fintype (A x i)] {f : ∀ x, (∀ i, A x i) → K x}

omit [∀ x i, Fintype (A x i)] in
theorem ShapeRead.cursor (h : ShapeRead enc r d m) (a : ∀ x i, A x i ≃ Fin (m x i)) :
    Positions ((cells a).inspect enc) (A := fun y => A y.1)
      (fun y => a y.1) (fun y => y.2) := by
  have ht := (cells a).origin (ε := false) (ok := fun _ => True) (enc := enc)
  let Z := Σ x, ∀ i, A x i
  exact (h.read Sigma.fst ht).expose (A := fun y : Z => A y.1) (v := fun y : Z => y.2)
    (a := fun y : Z => a y.1) ((cells a).element (enc := enc))

theorem ShapeRead.sum (h : ShapeRead enc r d m)
    (b : e.RingOps false (fun _ => True) enc) (a : ∀ x i, A x i ≃ Fin (m x i))
    (read : ∀ {Y : Type} {code : Y → Word} (t : Y → X) (v : ∀ y i, A (t y) i),
      Computes code (fun y => enc (t y)) → Positions code (fun y => a (t y)) v →
      (e.pull t).Item false (fun _ => True) code (fun y => f (t y) (v y))) :
    e.Item false (fun _ => True) enc (fun x => ∑ v, f x v) := by
  have hc := h.clock a
  have ht := (cells a).origin (ε := false) (ok := fun _ => True) (enc := enc)
  exact b.sum (f := f) (d := cells a) hc (read Sigma.fst (fun y => y.2) ht (h.cursor a))

end Holant.Oracle
