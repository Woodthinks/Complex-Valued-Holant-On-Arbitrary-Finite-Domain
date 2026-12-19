import Holant.ClassicalSelected

/-!
# The common slice space of each parent sector

Each nonzero branch has exactly the weighted matrix units of its
parent as its slice space. Both inclusions are linear equalities over
the complex numbers, with actual inputs realizing the individual units.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel ClassicalSum
open scoped MatrixOrder ComplexOrder Kronecker

namespace Center

open Conditional MatchedSpace ClassicalSum.Slice

variable {X Y A I : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype A]

def slicing (R : Op (X × Y)) : Op Y →ₗ[ℂ] Op X where
  toFun := contraction R
  map_add' := by
    intro U V
    ext
    simp [contraction,mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro c U
    ext
    simp [contraction,Finset.mul_sum,mul_left_comm]

def slices (R : Op (X × Y)) := LinearMap.range (slicing R)

def sector (M : Blocks X Y) (j : Fin M.n) :=
  Submodule.span ℂ (Set.range (fun p : M.A j × M.A j => spectator M j p.1 p.2))

omit [Fintype X] in
theorem slices_mem (R : Op (X × Y)) (D : Op Y) : contraction R D ∈ slices R :=
  ⟨D,rfl⟩

theorem unit_mem (M : Blocks X Y) (j : Fin M.n) (a d : M.A j) :
    spectator M j a d ∈ sector M j := Submodule.subset_span ⟨(a,d),rfl⟩

variable [DecidableEq X] [DecidableEq Y] [DecidableEq A]

theorem read_mem (M : Blocks X Y) (j : Fin M.n) (D : Op Y) :
    block M j * contraction M.rho D ∈ sector M j := by
  rw [block_slices]
  refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun d _ => ?_
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (unit_mem M j a d))

variable {E : I → Op A} {R : I → Op (X × Y)}
  {M : Blocks X (A × Y)} {c : ℂ}

theorem contained (h : Sectors E) (hc : c ≠ 0) (he : M.rho = c • retain E R)
    (i : I) (j : Fin M.n) (hp : (R i).PosSemidef)
    (hl : block M j * Channel.left (R i) = Channel.left (R i)) :
    slices (R i) ≤ sector M j := by
  rintro _ ⟨D,rfl⟩
  have hm := read_mem M j ((E i)ᵀ ⊗ₖ D)
  rw [he,contraction_smul,Center.selected h,Matrix.mul_smul,Matrix.mul_smul,
    (branch_support hp ((sector_list M).adj _) hl D).1,smul_smul] at hm
  exact (sector M j).smul_mem_iff (mul_ne_zero hc (h.strict i).ne') |>.mp hm

theorem generates (h : Sectors E) (hc : c ≠ 0) (he : M.rho = c • retain E R)
    (i : I) (j : Fin M.n)
    (hl : block M j * Channel.left (R i) = Channel.left (R i)) (hn : Channel.left (R i) ≠ 0) :
    sector M j ≤ slices (R i) := by
  let Q := (E i)ᵀ ⊗ₖ (1 : Op Y)
  have hq : Commutes M Q := selector_commutes h he i
  have hx : block M j * contraction M.rho Q ≠ 0 := by
    unfold Q
    rw [he,contraction_smul,Center.selected h,Change.contraction_id,
      Matrix.mul_smul,Matrix.mul_smul,hl]
    exact smul_ne_zero hc (smul_ne_zero (h.strict i).ne' hn)
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨a,d⟩,rfl⟩
  have ht := Center.extract hq j a d
  unfold Q at ht
  rw [he,contraction_smul,select_slice h,smul_smul] at ht
  have hk := (slices (R i)).smul_mem c (slices_mem (R i)
    (reduce (E i) (M.reverse.shared j a d)))
  rw [ht] at hk
  exact (slices (R i)).smul_mem_iff (mul_ne_zero (read_ne hq j hx d)
    (scalar_ne M j a d)) |>.mp hk

theorem common_space (h : Sectors E) (hc : c ≠ 0) (he : M.rho = c • retain E R)
    (i : I) (j : Fin M.n) (hp : (R i).PosSemidef)
    (hl : block M j * Channel.left (R i) = Channel.left (R i)) (hn : Channel.left (R i) ≠ 0) :
    slices (R i) = sector M j :=
  le_antisymm (contained h hc he i j hp hl) (generates h hc he i j hl hn)

end Center

end Holant.Pauli

