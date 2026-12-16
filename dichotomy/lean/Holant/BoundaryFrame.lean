import Holant.Frame

/-! Frames for tensor, adjoint and wire vertices. The type of a pin
determines which member of the unitary pair acts on that coordinate. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Directed

open Gauge
variable {D : Type} [Fintype D] [DecidableEq D]
variable (u : Bool → Rot D)

def direction := kernel (fun a => unit (u a))

theorem opposite_frame (p : Port) (i j : D) :
    direction u (opposite p) i j = star (direction u p i j) := by
  rcases p with ⟨a,_|_⟩
  · rfl
  · exact (star_star _).symm

theorem row_frame (p : Port) (i j : D) :
    (∑ k, direction u p i k * star (direction u p j k)) = if i = j then 1 else 0 := by
  rcases p with ⟨a,_|_⟩
  · exact orthogonal_row _ _ _
  · change (∑ k, star (u a i k) * star (star (u a j k))) = _
    simpa only [star_star, mul_comm, eq_comm] using orthogonal_row (u a) j i

theorem col_frame (p : Port) (i j : D) :
    (∑ k, direction u p k i * star (direction u p k j)) = if i = j then 1 else 0 := by
  rcases p with ⟨a,_|_⟩
  · exact orthogonal_col _ _ _
  · change (∑ k, star (u a k i) * star (star (u a k j))) = _
    simpa only [star_star, mul_comm, eq_comm] using orthogonal_col (u a) j i

def pinFrame (i : Site) (j : Fin (arity i)) : D → D → ℂ := direction u (color i j)

theorem vertex_frame (T : Four D) (i : Site) (x : Fin (arity i) → D) :
    weight (rotate u T) i x =
    ∑ y, weight T i y * ∏ j, pinFrame u i j (x j) (y j) := by
  cases i with
  | tensor adj =>
    let e := order.arrowCongr (Equiv.refl D)
    cases adj
    · change (∑ y : Port → D, T y * ∏ p, direction u p ((x ∘ order.symm) p) (y p)) =
        ∑ y : Fin 4 → D, T (y ∘ order.symm) * ∏ j, direction u (order j) (x j) (y j)
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun y _ => ?_
      change T (y ∘ order.symm) * ∏ p, direction u p (x (order.symm p)) (y (order.symm p)) = _
      rw [← order.prod_comp]
      simp
    · change star (∑ y : Port → D, T y * ∏ p, direction u p ((x ∘ order.symm) p) (y p)) =
        ∑ y : Fin 4 → D, star (T (y ∘ order.symm)) *
          ∏ j, direction u (opposite (order j)) (x j) (y j)
      rw [← e.sum_comp,star_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      change star (T (y ∘ order.symm) * ∏ p, direction u p (x (order.symm p)) (y (order.symm p))) = _
      rw [← order.prod_comp, star_mul, mul_comm, star_prod]
      simp [opposite_frame]
  | wire a =>
    change (if x (0 : Fin 2) = x (1 : Fin 2) then (1 : ℂ) else 0) =
      ∑ y : Fin 2 → D, (if y 0 = y 1 then (1 : ℂ) else 0) * ∏ j : Fin 2,
        direction u (a,decide (j.val = 1)) (x j) (y j)
    rw [← (two (D := D)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.prod_univ_two]
    change _ = ∑ i, ∑ j, (if i = j then (1 : ℂ) else 0) *
      (u a (x (0 : Fin 2)) i * star (u a (x (1 : Fin 2)) j))
    simp [ite_mul]
    exact (orthogonal_row (u a) _ _).symm

variable {a b c : ℕ} (g : Test a b c)

theorem paired : g.graph.Paired (pinFrame u) := by
  intro e i j
  unfold Wiring.onSlot pinFrame
  have h := g.typed e
  dsimp only at h ⊢
  simp only [h, opposite_frame, col_frame]

def boundaryColor (b : Ends a b c) : Port :=
  let s := g.graph.pin.symm (.inr b)
  color (g.graph.label s.1) s.2

theorem test_frame (T : Four D) (x : Ends a b c → D) :
    g.graph.eval (weight (rotate u T)) x = ∑ z, g.graph.eval (weight T) z *
      ∏ j, direction u (boundaryColor g j) (x j) (z j) := by
  rw [show weight (rotate u T) = _ from funext fun i => funext (vertex_frame u T i)]
  exact g.graph.frames _ (paired u g) _ x

variable {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}

/-- Tensor product of all boundary frames on one bundle, in its prescribed
indexing. A bundle of length zero has the unit one-dimensional frame. -/
def bundleRot (s : Fin n → Port) (e : X ≃ (Fin n → D)) : Rot X :=
  ⟨Matrix.of fun x y => ∏ j, direction u (s j) (e x j) (e y j),
    Matrix.mem_unitaryGroup_iff.mpr (by
      ext x y
      simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Matrix.of_apply, Matrix.one_apply, star_prod, ← Finset.prod_mul_distrib]
      have h := Fintype.prod_sum (κ := fun _ : Fin n => D) (fun j i =>
        direction u (s j) (e x j) i * star (direction u (s j) (e y j) i))
      rw [← e.sum_comp] at h
      rw [← h]
      simp only [row_frame,Fintype.prod_ite_zero, ← funext_iff, e.injective.eq_iff,Finset.prod_const_one])⟩

end Holant.Directed
