import Holant.TorusDensity

/-! Realizing arbitrary simultaneous logarithmic tilts by the occupied
return gates, with one shared normalization at the vertex. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Change
open Channel Gauge Mixing Matrix Finset Bundle
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {I : Type} [Fintype I] [DecidableEq I]
    {K : I → Type} [∀ i, Fintype (K i)] [∀ i, Nonempty (K i)] [∀ i, DecidableEq (K i)]
    {R : ∀ i, Set (Op (K i))} {g : Config K → ℂ}


namespace Torus

def mass (Q : ∀ i, Rot (K i)) (g : Config K → ℂ) (x : Config K) :=
  Complex.normSq (turn Q g x)

def Tiltable (R : ∀ i, Set (Op (K i))) (Q : ∀ i, Rot (K i)) (g : Config K → ℂ) : Prop :=
  ∀ z : ∀ i, K i → ℝ, (∀ i, z i ∈ toral (R i) (Q i)) →
    ∃ (f : Config K → ℂ) (c : ℝ), 0 < c ∧ Spot R f ∧
      ∀ x, mass Q f x = c * (mass Q g x * Real.exp (∑ i, z i (x i)))

omit [∀ i, Nonempty (K i)] in
theorem filter_mass (Q : ∀ i, Rot (K i)) (g : Config K → ℂ)
    (z : ∀ i, K i → ℝ) (c : ℂ) (x : Config K) :
    mass Q (c • (kron (fun i => filterAt (Q i) (z i) 1) *ᵥ g)) x =
      Complex.normSq c * (mass Q g x * Real.exp (∑ i, z i (x i))) := by
  simp only [mass,filterAt,map_smul,Pi.smul_apply,smul_eq_mul,amplitude,← Real.exp_sum,
    ← Finset.mul_sum,map_mul,Complex.normSq_ofReal,← Real.exp_add]
  rw [show ∀ a : ℝ, 1 / 2 * a + 1 / 2 * a = a by intro; ring,mul_comm (Real.exp _)]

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

theorem Included.tiltable (h : Included P S U g) (H : Physical S)
    (hr : Spot (fun i => returns (P i) S (U i)) g) (Q : ∀ i, Rot (K i)) :
    Tiltable (fun i => returns (P i) S (U i)) Q g := by
  intro z hz
  let T (i) := filterAt (Q i) (z i) 1
  let Z (i) := filterAt (Q i) (z i) (-1)
  have hl (i) : Z i * T i = 1 := filter_cancel _ _ _
  have hr' (i) : T i * Z i = 1 := by simpa using filter_cancel (Q i) (z i) (-1)
  have ht (i) : T i ∈ returns (P i) S (U i) := by
    let : DecidableEq (B i) := Classical.decEq _
    exact returns.closed (tilt_mem (hr.one_mem i) (hr.mul i) (hz i) (1 / 2))
  let a := kron T *ᵥ g
  have ha : a ≠ 0 := by
    intro e
    have he : kron Z *ᵥ a = g := by simp only [a,Matrix.mulVec_mulVec,kron_mul,hl,kron_one,Matrix.one_mulVec]
    rw [e,Matrix.mulVec_zero] at he
    have hg := hr.norm
    rw [← he] at hg
    simp [NormOne] at hg
  obtain ⟨c,hc,hn⟩ := normalize ha
  refine ⟨c • a,Complex.normSq c,Complex.normSq_pos.mpr hc,?_,filter_mass Q g z c⟩
  apply ((h.filtered H T ht).scale c).spot H hn
  intro i
  rw [slot_faithful]
  intro M N he
  dsimp only at he
  rw [slot_smul,slot_smul] at he
  exact (slot_faithful _ _).mp (kron_faithful T Z hl hr' g i (hr.full i))
    (smul_right_injective _ hc he)

end Holant.Pauli.Assembly
