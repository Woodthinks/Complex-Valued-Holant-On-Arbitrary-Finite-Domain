import Holant.ClassicalFinitePolar

/-!
# Uniform separation of unitary groups of bounded exponent

Near the identity the geometric sum is invertible, so a torsion element
of the prescribed exponent is the identity. A finite cover of the
unitary group then bounds the order uniformly, without choosing a basis
of the algebra of the group.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli
namespace FiniteForm

open Matrix Channel Gauge
open scoped Topology Classical

variable {X : Type} [Fintype X] [DecidableEq X]

def geometric (e : ℕ) (p : Rot X × Rot X) : Op X :=
  ∑ j ∈ Finset.range e, (p.1.valᴴ * p.2.val)^j

theorem geometric_open (e : ℕ) :
    IsOpen {p : Rot X × Rot X | IsUnit (geometric e p)} := by
  have a : Continuous (fun p : Rot X × Rot X => p.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have b : Continuous (fun p : Rot X × Rot X => p.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have h : Continuous (geometric (X := X) e) :=
    continuous_finsetSum _ fun j _ => (a.matrix_conjTranspose.matrix_mul b).pow j
  simp only [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  exact isOpen_ne_fun h.matrix_det continuous_const

theorem geometric_unit {e : ℕ} (he : 0 < e) (U : Rot X) :
    IsUnit (geometric e (U,U)) := by
  have hu : U.valᴴ * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
  simp only [geometric,hu,one_pow,Finset.sum_const,Finset.card_range,
    ← Nat.cast_smul_eq_nsmul ℂ]
  rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_smul,Matrix.det_one,mul_one]
  have hn : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
  exact (isUnit_iff_ne_zero.mpr hn).pow _

theorem geometric_unique {e : ℕ} {U V : Rot X}
    (h : IsUnit (geometric e (U,V))) (hpow : (U.valᴴ * V.val)^e = 1) : U = V := by
  have g := geom_sum_mul (U.valᴴ * V.val) e
  rw [hpow,sub_self] at g
  have t : U.valᴴ * V.val - 1 = 0 := by
    apply h.mul_right_inj.mp
    rw [mul_zero]
    exact g
  have hq : U.val * U.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.property
  apply Subtype.ext
  have s := congrArg (fun N => U.val * N) (sub_eq_zero.mp t)
  rw [← Matrix.mul_assoc,hq,one_mul,mul_one] at s
  exact s.symm

theorem separating_sets (X : Type) [Fintype X] [DecidableEq X] {e : ℕ} (he : 0 < e) :
    ∃ (N : ℕ) (label : Rot X → Fin N), ∀ U V, label U = label V →
      (U.valᴴ * V.val)^e = 1 → U = V := by
  let : CompactSpace (Rot X) := compact_rot
  have a (U : Rot X) : ∃ W : Set (Rot X), IsOpen W ∧ U ∈ W ∧
      ∀ A ∈ W, ∀ B ∈ W, IsUnit (geometric e (A,B)) := by
    obtain ⟨s,t,hs,hU,ht,hV,hst⟩ := mem_nhds_prod_iff'.mp
      ((geometric_open e).mem_nhds (geometric_unit he U))
    exact ⟨s ∩ t,hs.inter ht,⟨hU,hV⟩,fun A hA B hB => hst (a := (A,B)) ⟨hA.1,hB.2⟩⟩
  choose W hw hU g using a
  obtain ⟨t,h⟩ := isCompact_univ.elim_finite_subcover W hw
    (fun U _ => Set.mem_iUnion.mpr ⟨U,hU U⟩)
  have b (U : Rot X) : ∃ i : ↥t, U ∈ W i.val := by
    obtain ⟨V,hV,e⟩ := Set.mem_iUnion₂.mp (h (Set.mem_univ U))
    exact ⟨⟨V,hV⟩,e⟩
  choose f hf using b
  refine ⟨_,fun U => Fintype.equivFin ↥t (f U),fun U V heq hpow => ?_⟩
  have eq := (Fintype.equivFin ↥t).injective heq
  exact geometric_unique (g _ U (hf U) V (eq.symm ▸ hf V)) hpow

theorem bounded_order (X : Type) [Fintype X] [DecidableEq X] {e : ℕ} (he : 0 < e) :
    ∃ N : ℕ, ∀ G : Subgroup (Rot X), (∀ U : G, U.val.val^e = 1) →
      Nonempty ((↥G) ↪ Fin N) := by
  obtain ⟨N,lab,h⟩ := separating_sets X he
  refine ⟨N,fun G hg => ⟨⟨fun U => lab U.val,fun U V heq => ?_⟩⟩⟩
  exact Subtype.ext (h _ _ heq (hg (U⁻¹ * V)))

end FiniteForm

end Holant.Pauli

