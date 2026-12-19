import Holant.ChannelFlagCoding
import Holant.TorusView

/-!
# Padding as a tensor product of coordinate isometries

This identifies a padded active ket with the corresponding local
change of basis. It also gives the reverse change from rotated
coordinates back to the actual vertex ket.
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


def codeMatrix (p : Σ u, I u) : Matrix D (N.Kept p) ℂ :=
  Matrix.of fun d i => if N.code p i = d then 1 else 0

theorem code_iso (p : Σ u, I u) : (N.codeMatrix p)ᴴ * N.codeMatrix p = 1 := by
  ext i j
  simp [codeMatrix,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,
    eq_comm]

theorem code_kron (u : W) (t : I u → D) (x : Config (Local I N.Kept u)) :
    kron (fun i => N.codeMatrix ⟨u,i⟩) t x = if N.codeWord u x = t then 1 else 0 := by
  simp only [kron,codeMatrix,Matrix.of_apply]
  by_cases he : N.codeWord u x = t
  · rw [ite_eq_left he]
    exact Finset.prod_eq_one fun i _ => ite_eq_left (congrFun he i)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  rw [ite_eq_right he]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

theorem code_pad (f : ∀ u, Config (Local I N.Kept u) → ℂ) (u : W) :
    kron (fun i => N.codeMatrix ⟨u,i⟩) *ᵥ f u = N.pad f u := by
  funext t
  simp only [Matrix.mulVec,dotProduct,N.code_kron,ite_mul,one_mul,zero_mul]
  by_cases h : ∃ x, N.codeWord u x = t
  · obtain ⟨x,rfl⟩ := h
    simp only [(N.codeWord u).injective.eq_iff,Fintype.sum_ite_eq',pad_apply]
  rw [pad,dite_eq_right h]
  exact Finset.sum_eq_zero fun x _ => ite_eq_right (fun he => h ⟨x,he⟩)

variable (Q : ∀ p, Rot (N.Kept p))

def rotated (p : Σ u, I u) : Matrix D (N.Kept p) ℂ := N.inclusion p * (Q p).val

theorem rotated_iso (p : Σ u,I u) : (N.rotated Q p)ᴴ * N.rotated Q p = 1 := by
  have he : (N.inclusion p)ᴴ * N.inclusion p = 1 := (N.oriented p).iso
  rw [rotated,Matrix.conjTranspose_mul,Matrix.mul_assoc,
    ← Matrix.mul_assoc _ (N.inclusion p),he,Matrix.one_mul,rot_left]

def read (u : W) : Config (Local I N.Kept u) → ℂ :=
  Change.Torus.turn (fun i => Q ⟨u,i⟩) (N.activeKet u)

theorem read_restore (u : W) :
    kron (fun i => N.rotated Q ⟨u,i⟩) *ᵥ N.read Q u = N.ket u := by
  unfold rotated read
  rw [← kron_mul,← Matrix.mulVec_mulVec,Change.Torus.back]
  exact N.local_restore u

end Holant.Pauli.Sites