import Holant.TorusSites
import Holant.ClassicalRestriction

/-! The exact unnormalized filtered amplitude, together with a
diagonalization of every one-position reduced density. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Change
open Channel Gauge Mixing Matrix Finset Bundle
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {I : Type} [Fintype I] [DecidableEq I]
    {K : I → Type} [∀ i, Fintype (K i)] [∀ i, Nonempty (K i)] [∀ i, DecidableEq (K i)]
    {R : ∀ i, Set (Op (K i))} {g : Config K → ℂ}


namespace Torus


variable (Q : ∀ i, Rot (K i)) (g : Config K → ℂ) (z : ∀ i, K i → ℝ)

def filtered := kron (fun i => filterAt (Q i) (z i) 1) *ᵥ g

omit [∀ i, Nonempty (K i)] in
theorem filtered_apply (x : Config K) :
    turn Q (filtered Q g z) x = (Real.exp ((1/2) * ∑ i,z i (x i)) : ℂ) * turn Q g x := by
  simp only [filtered,filterAt,amplitude,← Real.exp_sum,← Finset.mul_sum]

theorem filtered_full (i : I) (hi : (reduced g (one K i)).PosDef) :
    (reduced (filtered Q g z) (one K i)).PosDef := by
  apply kron_faithful _ (fun i => filterAt (Q i) (z i) (-1)) _ _ _ i hi
  · exact fun _ => filter_cancel _ _ _
  · exact fun i => by simpa using filter_cancel (Q i) (z i) (-1)

theorem read_density (i : I) (p : K i → ℝ)
    (hp : realRotate (Q i) p = reduced g (one K i)) :
    reduced (turn Q g) (one K i) = diagonal (fun d => (p d : ℂ)) := by
  change reduced (kron (fun i => (Q i).valᴴ) *ᵥ g) _ = _
  rw [reduced_expand _ (by intro k; rw [Matrix.conjTranspose_conjTranspose,unitary_right]),← hp]
  exact expand_pull (rot_left (Q i)) _

end Torus
end Holant.Pauli.Change

namespace Holant.Pauli.Assembly

open Matrix Channel Cook.Directed Change
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {C D I X Y : Type} [Fintype I] [DecidableEq I]
  {B K : I → Type} [∀ i, Fintype (B i)] [∀ i, Fintype (K i)]
  [∀ i, Nonempty (B i)] [∀ i, Nonempty (K i)] [∀ i, DecidableEq (K i)]
  [Fintype C] [DecidableEq C] [Fintype D] {base : Cook.Directed.Bundle C}
  {s : Finset I} {j : I} {P : ∀ i, Placement C D (B i)}
  {S : Set (Gate base D)} {U : ∀ i, Matrix (B i) (K i) ℂ} {g : Config K → ℂ}

open Gauge Holant.Pauli.Change.Torus
variable [DecidableEq D] [Nonempty D]


theorem Included.tilted (h : Included P S U g) (H : Physical S)
    (hr : Spot (fun i => returns (P i) S (U i)) g) (Q : ∀ i, Rot (K i))
    (z : ∀ i, K i → ℝ) (hz : ∀ i, z i ∈ toral (returns (P i) S (U i)) (Q i)) :
    Included P S U (Change.Torus.filtered Q g z) := by
  apply h.filtered H
  intro i
  let : DecidableEq (B i) := Classical.decEq _
  exact returns.closed (tilt_mem (hr.one_mem i) (hr.mul i) (hz i) (1 / 2))

end Holant.Pauli.Assembly
