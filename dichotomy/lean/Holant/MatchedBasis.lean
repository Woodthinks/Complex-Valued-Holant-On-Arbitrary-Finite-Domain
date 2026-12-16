import Holant.MatchedSpectral

/-!
# A common quantum frame within each classical block

Choose spectral vectors on one primitive projection per class. Transport
along the partial isometries preserves their inner products. In this frame
every matrix unit has a common spectator, and weighting by the state inserts
exactly the spectator probabilities.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel

open Matrix
open scoped MatrixOrder ComplexOrder

variable {X Y Z K L : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype K] [Fintype L]


namespace Corners

variable [DecidableEq X] {A : SA X} {P Q H D : Op X}

variable {L : Labels}

omit [DecidableEq X] in
theorem transformed_inner (B C : Op X) (u v : X → ℂ) :
    star (B *ᵥ u) ⬝ᵥ C *ᵥ v = trace ((Bᴴ * C) * vecMulVec v (star u)) := by
  rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm _ (star u), Matrix.star_mulVec,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

namespace Chart

variable (C : Chart A D L)

abbrev Fibers := ∀ i : L.Index, Fiber D (C.P (L.anchor i))

def chooseFibers (hd : D.PosDef) : C.Fibers :=
  fun i => Classical.choice (fiber_exists hd (C.atom (L.anchor i)) (C.commute (L.anchor i)))

variable (F : C.Fibers)

abbrev Coord := Σ i, L.Row i × Fin (F i).dim

def liftVec (u : C.Coord F) : X → ℂ :=
  C.W ⟨u.1,u.2.1⟩ *ᵥ (F u.1).basis.vec u.2.2

theorem orth_liftVec (u v : C.Coord F) :
    star (C.liftVec F u) ⬝ᵥ C.liftVec F v = if u = v then 1 else 0 := by
  obtain ⟨i,a,b⟩ := u
  obtain ⟨j,d,c⟩ := v
  simp only [liftVec,transformed_inner]
  by_cases hij : i = j
  · subst j
    by_cases had : a = d
    · subst d
      rw [(C.leg ⟨i,a⟩).source]
      conv => lhs; arg 1; arg 1; rw [← (F i).support]
      change trace ((F i).basis.diagonal 1 * (F i).basis.unit c b) = _
      rw [Frame.diagonal_mul, Pi.one_apply, one_smul, Frame.unit_trace]
      simp [eq_comm]
    · rw [C.leg_orth _ _ (by simp [had])]
      simp [had]
  · rw [C.leg_orth _ _ (by simp [hij])]
    simp [hij]

def lifted : Frame X (C.Coord F) where
  vec := C.liftVec F
  orth := C.orth_liftVec F

theorem lifted_unit (i : L.Index) (a d : L.Row i) (b : Fin (F i).dim) :
    (C.lifted F).unit ⟨i,a,b⟩ ⟨i,d,b⟩ =
      C.W ⟨i,a⟩ * (F i).basis.unit b b * (C.W ⟨i,d⟩)ᴴ := by
  simp only [lifted,liftVec,Frame.unit,Matrix.star_mulVec,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul]

theorem lifted_sum (i : L.Index) (a d : L.Row i) (w : Fin (F i).dim → ℂ) :
    (∑ b, w b • (C.lifted F).unit ⟨i,a,b⟩ ⟨i,d,b⟩) =
      C.W ⟨i,a⟩ * (F i).basis.diagonal w * (C.W ⟨i,d⟩)ᴴ := by
  simp only [C.lifted_unit, Frame.diagonal, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul]

theorem shared_unit (i : L.Index) (a d : L.Row i) :
    (∑ b, (C.lifted F).unit ⟨i,a,b⟩ ⟨i,d,b⟩) = C.unit i a d := by
  have he := C.lifted_sum F i a d 1
  simp only [Pi.one_apply,one_smul,(F i).support] at he
  rw [he]
  exact congrArg (· * (C.W ⟨i,d⟩)ᴴ) (C.leg ⟨i,a⟩).right

variable {E : Op X → Op X}

theorem weighted_unit (hd : D.PosDef) (h : Preserves A D E) (i : L.Index) (a d : L.Row i) :
    D * C.unit i a d = weight D (C.P ⟨i,a⟩) •
      ∑ b, (F i).prob.mass b • (C.lifted F).unit ⟨i,a,b⟩ ⟨i,d,b⟩ := by
  rw [C.lifted_sum, (F i).density, unit, ← Matrix.mul_assoc,
    (C.leg ⟨i,a⟩).state_transport (C.atom _) (C.atom _) h hd (C.commute _), Matrix.smul_mul]

theorem state_trace (hd : D.PosDef) (h : Preserves A D E) (i : L.Index) (a d : L.Row i)
    (B : Op X) :
    trace (D * (C.unit i a d * B)) / weight D (C.P ⟨i,a⟩) =
      ∑ b, (F i).prob.mass b * trace ((C.lifted F).unit ⟨i,a,b⟩ ⟨i,d,b⟩ * B) := by
  rw [← Matrix.mul_assoc, C.weighted_unit F hd h, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul, mul_div_cancel_left₀ _ (weight_pos hd (C.atom _)).ne']
  simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]

theorem state_diagonal (hd : D.PosDef) (h : Preserves A D E) :
    (C.lifted F).diagonal
      (fun u => weight D (C.P ⟨u.1,u.2.1⟩) * (F u.1).prob.mass u.2.2) = D := by
  calc
    _ = ∑ u : L.Leaf, D * C.P u := by
      simp only [Frame.diagonal, Fintype.sum_sigma, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
      have he := C.weighted_unit F hd h i a a
      rw [C.unit_self, Finset.smul_sum] at he
      simpa only [smul_smul] using he.symm
    _ = D := by rw [← Matrix.mul_sum,C.total, Matrix.mul_one]

end Chart
end Corners
end Holant.Channel