import Holant.ClassicalSlotSlice
import Holant.ClassicalEmbedded

/-!
# Scalar and full internal factors

A minimal physical grid exposes either a scalar action or a full
matrix action after removing the spectators. This yields a terminal
matched cut on the actual slot coordinates.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace Holant.Pauli

open Matrix Channel
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Slot

open Center MatchedSpace

variable {X Y A B C D : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype C] [Fintype D] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
  [Nonempty B] {U : Matrix X (A × B) ℂ}
  {M : Blocks X Y} {j : Fin M.n}

omit [DecidableEq C] in
theorem onto_action (hb : Subsingleton B) (W : Matrix A (C × B) ℂ) (hw : W * Wᴴ = 1) :
    Function.Surjective (action W) := by
  intro D
  obtain ⟨b⟩ := ‹Nonempty B›
  let F := expand Wᴴ D
  let T := Matrix.of fun (a d : C) => F (a,b) (d,b)
  have h : T ⊗ₖ (1 : Op B) = F := by
    ext ⟨u,x⟩ ⟨v,y⟩
    rw [hb.elim x b,hb.elim y b,Matrix.kronecker_apply,Matrix.one_apply_eq,mul_one]
    rfl
  refine ⟨T,?_⟩
  rw [action_apply,h,show F = expand Wᴴ D from rfl,expand_comp,hw,expand,
    Matrix.one_mul,Matrix.conjTranspose_one,Matrix.mul_one]

omit [Nonempty B] in
theorem Split.read (g : Split U M j) (T : Op (M.A j)) :
    action U (action g.V T) = action (Center.chart M j) T := by
  rw [Matrix.matrix_eq_sum_single T,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have he : Matrix.single a d (T a d) = T a d • Matrix.single a d (1 : ℂ) := by
    rw [Matrix.smul_single,smul_eq_mul,mul_one]
  rw [he,map_smul,map_smul,map_smul,g.unit,chart_shared]

theorem Split.all (g : Split U M j) (hu : Uᴴ * U = 1) (hp : U * Uᴴ = block M j)
    (hs : sector M j ≤ LinearMap.range (action U)) (hn : Subsingleton (Fin g.n))
    (D : Op A) : action U D ∈ sector M j := by
  rw [unit_range] at *
  obtain ⟨T,ht⟩ := hs (LinearMap.mem_range_self (tensorMap (Center.chart M j) (beta M j)) 1)
  obtain ⟨P,hP⟩ := right_surjective M j hu hp T ht D
  change P * T = D at hP
  let _ : Nonempty (Fin g.n) := ⟨⟨0,g.positive⟩⟩
  obtain ⟨Q,rfl⟩ := onto_action hn g.V g.onto P
  refine ⟨Q,?_⟩
  rw [← hP,← action_mul hu,g.read,show action U T = weight M j from ht,Slot.weighted]

omit [Nonempty B] in
theorem action_trace (hu : Uᴴ * U = 1) (D : Op A) :
    trace (action U D) = trace D * (Fintype.card B : ℂ) := by
  rw [action_apply,expand_trace hu,Matrix.trace_kronecker,Matrix.trace_one]

theorem Split.terminal (g : Split U M j) (hu : Uᴴ * U = 1) (hp : U * Uᴴ = block M j)
    {T : Op (A × C)} (hm : Matched T)
    (hs : (slices T).map (action U) = sector M j)
    (ht : Subsingleton (M.A j) ∨ Subsingleton (Fin g.n)) :
    Terminal T := by
  obtain ⟨N,rfl⟩ := hm
  rcases ht with ha|hb
  · have hi (D : Op A) (hd : D ∈ slices N.rho) :
        action U D = (trace D * (Fintype.card B : ℂ)) • weight M j := by
      have he : action U D ∈ sector M j := by rw [← hs]; exact ⟨_,hd,rfl⟩
      rw [unit_range] at he
      rw [← action_trace hu]
      exact singleton_formula M j ha (Center.chart_iso M j) _ he
    have hl := slices_mem N.rho 1
    rw [Change.contraction_id] at hl
    apply scalar_terminal
    intro D hd
    apply faithful hu
    rw [hi _ hd,map_smul,hi _ hl,left_trace,N.rho_trace,one_mul,smul_smul]
  · apply onto_terminal
    intro D
    have hsub : sector M j ≤ LinearMap.range (action U) := by
      rw [← hs]
      rintro _ ⟨D,_,rfl⟩
      exact ⟨D,rfl⟩
    have hd := g.all hu hp hsub hb D
    rw [← hs] at hd
    obtain ⟨P,hP,hD⟩ := hd
    exact faithful hu hD ▸ hP

end Slot

end Holant.Pauli

