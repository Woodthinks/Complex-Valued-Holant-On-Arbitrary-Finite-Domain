import Holant.ResidueBookedEvaluation

/-! The physical letter of a displayed column reads the same toral
weight as the underlying product word in the calibrated slots. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Matrix Channel Cook.Directed Change Gauge
open Channel.Filtration
open Channel.Filtration.Controlled (inc)
open Holant.Pauli.Torus
open scoped Classical

variable {C D W : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  [Fintype W] {I : W → Type} [∀ w,Fintype (I w)] [∀ w,DecidableEq (I w)]
  {G : Bundle C} {S : Set (Gate G D)} {N : Sites S I (fun _ => D)}
  {r : N.Toral} {W₀ : N.Selection} {A : W₀.Diagonal r} {F : W₀.Slots}
  {pin : (Σ v,I v) ≃ C × Bool} {P : Plan pin A F} (B : P.Viewed)

theorem loc_weight (H : Pauli.Physical S) (aligned : Aligned N.sides pin) (read : Reads A F)
    (p : Σ v,I v) (j : (W₀.item p).J) (x : Config ((W₀.item p).L.T j))
    {f : D → ℝ} (hf : f ∘ r.a p ∈ toral (N.returnSet p) (r.Q p)) :
    f (r.refined pin (pin p).1 (B.loc p ⟨j,x⟩)) = f (r.a p ((A p).label j x)) := by
  let p₀ := (pin p).1
  let d := B.loc p ⟨j,x⟩
  let C := Sites.matrixAtPort pin P.u p
  let V := Profile.basis (F p)
  let Q := N.rotated r.Q p
  let R := Qᴴ * V
  have expr : B.U p * V = C * N.codeMatrix p * R := by
    change _ = Sites.matrixAtPort pin P.u p * N.codeMatrix p *
      ((N.rotated r.Q p)ᴴ * Profile.basis (F p))
    rw [← B.cols p,Matrix.mul_assoc (B.U p),← Matrix.mul_assoc (N.rotated r.Q p),
      Profile.active_rotated,← Profile.basis_proj (F p),Matrix.mul_assoc,Profile.basis_iso,Matrix.mul_one]
  have Hc : (C * N.codeMatrix p * R) d ⟨j,x⟩ = 1 := by
    rw [← expr]
    change (B.U p * Profile.basis (F p)) (B.loc p ⟨j,x⟩) ⟨j,x⟩ = 1
    rw [B.port,inc,Matrix.of_apply,ite_eq_left rfl]
  have coef (i : N.Kept p) : (C * N.codeMatrix p) d i = C d (N.code p i) := by
    rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem (N.code p i) (Finset.mem_univ _)]
    · simp [Sites.codeMatrix]
    · intro y _ h
      simp [Sites.codeMatrix,h.symm]
  rw [Matrix.mul_apply] at Hc
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Hc.trans_ne one_ne_zero)
  have same : r.refined pin p₀ d = r.refined pin p₀ (N.code p i) := by
    have e : C d (N.code p i) ≠ 0 := (coef i) ▸ left_ne_zero_of_mul hi
    have h := P.preserves p₀
    unfold C Sites.matrixAtPort Sites.primal at e
    cases hside : (pin p).2 <;> rw [hside] at e
    · exact h.1 _ _ e
    · exact (h.2 _ _ e).symm
  have row : Profile.basisChange (F p) r i ⟨j,x⟩ ≠ 0 := right_ne_zero_of_mul hi
  rw [Profile.change_apply] at row
  exact (congrArg f (same.trans (r.refined_code aligned p i))).trans
    ((A p).adapt j H (read p j) i x row (f ∘ r.a p) hf)

end Holant.Pauli.Sites.Selection.Plan.Viewed
