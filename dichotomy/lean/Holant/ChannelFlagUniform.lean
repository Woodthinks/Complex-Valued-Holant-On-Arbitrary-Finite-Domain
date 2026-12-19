import Holant.ChannelFlagFine
import Holant.ChannelFlagPinAxis

/-!
# Covariance of the registered marginal identities

For a registered tensor and its algebraic dual, the one-site and
two-site moments are scalar traces. The diagonal restrictions of
these identities are exactly the flatness used by the rigidity lemma.
-/


set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
namespace Rigid

open Finset Module
open scoped Classical

variable {I K : Type} [Field K] [Fintype I] {X : I → Type} [∀ i, Fintype (X i)]

open Matrix Controlled
variable [DecidableEq I] [∀ i, DecidableEq (X i)]

structure Uniform (f d : Word X → K) : Prop where
  mass : d ⬝ᵥ f ≠ 0
  single : ∀ i, ∃ c : K, c ≠ 0 ∧ ∀ M : Matrix (X i) (X i) K,
    d ⬝ᵥ ((Axes.axis i M) *ᵥ f) = c * trace M
  pair : ∀ i j, i ≠ j → ∃ c : K,
    ∀ (M : Matrix (X i) (X i) K) (N : Matrix (X j) (X j) K),
    d ⬝ᵥ (Axes.axis i M *ᵥ (Axes.axis j N *ᵥ f)) = c * trace M * trace N

def forward (q : Axes.Changes K X) (f : Word X → K) :=
  (Axes.together q).val *ᵥ f

def opposite (q : Axes.Changes K X) (d : Word X → K) :=
  d ᵥ* (Axes.together q).inv

variable {f d : Word X → K}

theorem cancel_pairing (q : Axes.Changes K X) (f d : Word X → K) :
    opposite q d ⬝ᵥ forward q f = d ⬝ᵥ f := by
  unfold opposite forward
  rw [← dotProduct_mulVec,mulVec_mulVec,Units.inv_val,one_mulVec]

theorem axis_move (i : I) (q : Axes.Changes K X) (M : Matrix (X i) (X i) K)
    (f : Word X → K) :
    Axes.axis i M *ᵥ forward q f =
      forward q (Axes.axis i (conj (q i)⁻¹ M) *ᵥ f) := by
  unfold forward Axes.axis
  rw [mulVec_mulVec,mulVec_mulVec]
  congr 1
  change Axes.tensor _ * Axes.tensor (fun j => (q j).val) =
    Axes.tensor (fun j => (q j).val) * Axes.tensor _
  rw [← Axes.tensor_mul,← Axes.tensor_mul]
  apply congrArg Axes.tensor
  funext j
  by_cases he : j = i
  · subst j
    simp [Axes.slot,conj,← Matrix.mul_assoc]
  simp [Axes.slot,he]

omit [DecidableEq I] [Fintype I] in
theorem trace_move (i : I) (q : Axes.Changes K X) (M : Matrix (X i) (X i) K) :
    trace (conj (q i)⁻¹ M) = trace M := by
  change trace ((q i).inv * M * (q i).val) = _
  rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,(q i).val_inv,Matrix.one_mul]

theorem Uniform.change (h : Uniform f d) (q : Axes.Changes K X) :
    Uniform (forward q f) (opposite q d) := by
  refine ⟨(cancel_pairing q f d).trans_ne h.mass,fun i => ?_,fun i j hne => ?_⟩
  · obtain ⟨c,hn,hc⟩ := h.single i
    exact ⟨c,hn,fun M => by rw [axis_move,cancel_pairing,hc,trace_move]⟩
  obtain ⟨c,hc⟩ := h.pair i j hne
  exact ⟨c,fun M N => by rw [axis_move,axis_move,cancel_pairing,hc,trace_move,trace_move]⟩

theorem axis_select (i : I) (a : X i) (f : Word X → K) (t : Word X) :
    (Axes.axis i (Matrix.single a a 1) *ᵥ f) t = if t i = a then f t else 0 := by
  change ∑ y : Word X, Axes.axis i (Matrix.single a a 1) t y * f y = _
  rw [sum_eq_single_of_mem t (mem_univ t)]
  · rw [Axes.axis_at _ _ _ _ (fun _ _ => rfl)]
    by_cases h : t i = a
    · simp [h]
    simp [ne_comm.mp h,h]
  intro u _ hu
  by_cases he : ∀ j, j ≠ i → t j = u j
  · rw [Axes.axis_at _ _ _ _ he]
    have hn : a ≠ t i ∨ a ≠ u i := by
      by_contra! h
      exact hu (funext fun j => if e : j = i then by subst j; exact h.2.symm.trans h.1
        else (he j e).symm)
    rcases hn with h|h <;> simp [h]
  rw [Axes.axis_away _ _ _ _ he,zero_mul]

theorem Uniform.flat (h : Uniform f d) : Flat (fun t => d t * f t) := by
  refine ⟨h.mass,fun i => ?_,fun i j hne a => ?_⟩
  · obtain ⟨c,hn,hc⟩ := h.single i
    refine ⟨c,hn,fun a => ?_⟩
    simpa [slice,dotProduct,axis_select,mul_ite,sum_filter] using hc (Matrix.single a a 1)
  obtain ⟨c,hc⟩ := h.pair i j hne
  refine ⟨c,fun b => ?_⟩
  simpa [slice,dotProduct,axis_select,mul_ite,sum_filter] using hc (Matrix.single a a 1) (Matrix.single b b 1)


end Rigid
end Holant.Channel.Filtration