import Holant.ChannelFlagSaturatedRotation
import Holant.EmpiricalSpin
import Holant.TorusDensity

/-! Independent edge phases provide a dual phase at the opposite incidence. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace Holant.Pauli.Sites.Toral
open Matrix Channel Cook.Directed Conditional Change Assembly Gauge Finset
open Holant.Pauli.Torus Holant.Cartan Holant.Cartan.Network
open Channel.Filtration.Local Channel.Saturation
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  [Nonempty D] {N : Sites S I (fun _ => D)} (r : N.Toral)

abbrev AxisAngle (p : Σ v,I v) := ↥(toral (N.returnSet p) (r.Q p))
abbrev PhaseList := ∀ p,r.AxisAngle p

variable [DecidableEq D]

def pivot (p : Σ v,I v) (x : r.AxisAngle p) :=
  rotate (N.rotated r.Q p) x.val

theorem pivot_iso (p : Σ v,I v) (x : r.AxisAngle p) :
    (r.pivot p x)ᴴ * r.pivot p x = 1 :=
  rotate_iso _ _ (N.rotated_iso r.Q p)

theorem pivot_pair (he : ∀ p,N.e p = Equiv.refl D) (t : N.Sources)
    (x : r.AxisAngle t.val) (y : r.AxisAngle (N.σ t.val))
    (h : ∀ j,y.val (N.orientedEquiv t j) = -x.val j) :
    r.pivot (N.σ t.val) y = (r.pivot t.val x)ᴴᵀ := by
  refine rotate_mirror _ _ _ _ (N.orientedEquiv t) (fun d i => ?_) h
  have ht := N.rotated_column r.Q r.frames.2 t d i
  rw [he] at ht
  exact ht

theorem pivot_dual (he : ∀ p,N.e p = Equiv.refl D) (p : Σ v,I v)
    (x : r.AxisAngle (N.σ p)) :
    ∃ y : r.AxisAngle p,r.pivot (N.σ p) x = (r.pivot p y)ᴴᵀ := by
  obtain ⟨k,rfl⟩ := N.sides.surjective p
  cases k with
  | inl t =>
    change r.AxisAngle (N.σ t.val) at x
    have h : x.val ∘ N.orientedEquiv t ∈ toral (N.returnSet t.val) (r.Q t.val) := by
      apply (r.frames.transfer t _).mp
      have e : (x.val ∘ N.orientedEquiv t) ∘ (N.orientedEquiv t).symm = x.val := by
        funext j; simp
      exact e.symm ▸ x.property
    refine ⟨⟨-(x.val ∘ N.orientedEquiv t),Submodule.neg_mem _ h⟩,
      r.pivot_pair he t _ x (fun j => ?_)⟩
    exact (neg_neg _).symm
  | inr t =>
    change ∃ y : r.AxisAngle (N.σ t.val),
      r.pivot (N.σ (N.σ t.val)) x = (r.pivot (N.σ t.val) y)ᴴᵀ
    change r.AxisAngle (N.σ (N.σ t.val)) at x
    revert x
    rw [N.invol]
    intro x
    let y : r.AxisAngle (N.σ t.val) := ⟨(-x.val) ∘ (N.orientedEquiv t).symm,
      (r.frames.transfer t _).mpr (Submodule.neg_mem _ x.property)⟩
    refine ⟨y,?_⟩
    rw [r.pivot_pair he t x y (by intro j; simp [y])]
    ext i j; simp

def varying (U : (Σ v,I v) → Op D) (z : r.PhaseList) (p : Σ v,I v) :=
  U p * r.pivot p (z p)

theorem varying_zero (U : (Σ v,I v) → Op D) : r.varying U 0 = U := by
  funext p
  change U p * rotate (N.rotated r.Q p) 0 = _
  rw [rotate_zero,Matrix.mul_one]

theorem varying_iso (U : (Σ v,I v) → Op D) (hu : ∀ p,(U p)ᴴ * U p = 1)
    (z : r.PhaseList) (p : Σ v,I v) :
    (r.varying U z p)ᴴ * r.varying U z p = 1 := by
  rw [varying,Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (U p)ᴴ,
    hu,Matrix.one_mul,r.pivot_iso]

theorem varying_dual (U : (Σ v,I v) → Op D) (he : ∀ p,N.e p = Equiv.refl D)
    (p : Σ v,I v) (hd : U (N.σ p) = (U p)ᴴᵀ) (z : r.PhaseList) :
    ∃ t,r.varying U z (N.σ p) = (r.varying U t p)ᴴᵀ := by
  obtain ⟨y,hy⟩ := r.pivot_dual he p (z _)
  refine ⟨Function.update (0 : r.PhaseList) p y,?_⟩
  rw [varying,varying,Function.update_self,hd,hy,Matrix.conjTranspose_mul,Matrix.transpose_mul]

end Holant.Pauli.Sites.Toral
