import Holant.ChannelFlagDualFrame
import Holant.ChannelFlagOccupied

/-!
# A simultaneous ambient change of basis

The computational orientation of an edge and the selected source of a
physical pair can differ. Choosing the dual unit at a reversed source
gives one change of coordinates on the original network.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Holant.Pauli.Sites

open Matrix Cook.Directed Change
open scoped Classical

variable {C X W D : Type} [Fintype C] [DecidableEq C] [Fintype X]
  {A : Cook.Directed.Bundle C} {S : Set (Gate A X)}
  [Fintype W] {I : W → Type} [∀ u, Fintype (I u)] [∀ u, DecidableEq (I u)]
  [Fintype D] [Nonempty D] (N : Sites S I (fun _ => D))

open Gauge Channel


variable [DecidableEq D] (pin : (Σ v, I v) ≃ C × Bool)

def primal (g : (M D)ˣ) (b : Bool) : M D := if b then g.invᵀ else g.val

def pairedUnit (g : (M D)ˣ) : (M D)ˣ where
  val := g.invᵀ
  inv := g.valᵀ
  val_inv := by rw [← Matrix.transpose_mul,g.val_inv,Matrix.transpose_one]
  inv_val := by rw [← Matrix.transpose_mul,g.inv_val,Matrix.transpose_one]

theorem lift_group (hσ : N.σ = Many.Local.other pin) (P : (Σ v,I v) → M D → Prop)
    (h : ∀ t : N.Sources, ∃ g : (M D)ˣ, P t.val g.val ∧ P (N.σ t.val) g.invᵀ) :
    ∃ g : Many.Group C D, ∀ p, P p (primal (g (pin p).1) (pin p).2) := by
  have hh (c : C) : ∃ g : (M D)ˣ, P (pin.symm (c,false)) g.val ∧
      P (pin.symm (c,true)) g.invᵀ := by
    have hi : N.σ (pin.symm (c,false)) = pin.symm (c,true) := by
      rw [hσ]
      apply pin.injective
      rw [Many.Local.apply_other,pin.apply_symm_apply,pin.apply_symm_apply]
      rfl
    by_cases hs : N.source (pin.symm (c,false))
    · obtain ⟨g,hg,hg'⟩ := h ⟨_,hs⟩
      exact ⟨g,hg,hi ▸ hg'⟩
    have ht := (N.opposite (pin.symm (c,false))).mpr hs
    obtain ⟨g,hg,hg'⟩ := h ⟨_,ht⟩
    refine ⟨pairedUnit g,?_,?_⟩
    · exact (N.invol (pin.symm (c,false))) ▸ hg'
    change P _ g.valᵀᵀ
    rw [Matrix.transpose_transpose,← hi]
    exact hg
  choose g hg using hh
  refine ⟨g,fun p => ?_⟩
  obtain ⟨⟨c,b⟩,rfl⟩ := pin.symm.surjective p
  rw [pin.apply_symm_apply]
  cases b
  · exact (hg c).1
  · exact (hg c).2

theorem ambient_group (hσ : N.σ = Many.Local.other pin) (he : ∀ p,N.e p = Equiv.refl D)
    (Q : ∀ p, Rot (N.Kept p)) (h : N.Paired Q) :
    ∃ g : Many.Group C D, ∀ p, primal (g (pin p).1) (pin p).2 * N.rotated Q p = N.codeMatrix p := by
  apply N.lift_group pin hσ (fun p M => M * N.rotated Q p = N.codeMatrix p)
  intro t
  obtain ⟨U,hu,hv⟩ := N.paired_iso Q he h t
  exact ⟨⟨U.val,U.valᴴ,rot_right U,rot_left U⟩,hu,hv⟩

omit [Fintype C] [DecidableEq C] [Fintype W] [Nonempty D] in
theorem local_kron (g : Many.Group C D) (f : ∀ u,(I u → D) → ℂ) (u : W) :
    Many.Local.act pin g f u =
      kron (fun i => primal (g (pin ⟨u,i⟩).1) (pin ⟨u,i⟩).2) *ᵥ f u := by
  funext x
  refine Finset.sum_congr rfl fun y _ => congrArg (· * f u y)
    (Finset.prod_congr rfl fun i _ => ?_)
  simp only [primal]
  split <;> rfl

theorem ambient_read (hσ : N.σ = Many.Local.other pin) (he : ∀ p,N.e p = Equiv.refl D)
    (Q : ∀ p, Rot (N.Kept p)) (h : N.Paired Q) :
    ∃ g : Many.Group C D, Many.Local.act pin g N.ket = N.pad (N.read Q) := by
  obtain ⟨g,hg⟩ := N.ambient_group pin hσ he Q h
  refine ⟨g,funext fun u => ?_⟩
  rw [local_kron,← N.read_restore Q u,Matrix.mulVec_mulVec,kron_mul,← N.code_pad]
  simp only [hg]

end Holant.Pauli.Sites