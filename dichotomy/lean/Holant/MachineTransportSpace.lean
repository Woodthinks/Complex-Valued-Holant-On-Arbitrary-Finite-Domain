import Holant.MachineTransportShared

/-!
# The intrinsic transport space

The shared algebra is both the solution space of the pure push
equations and the space obtained from all slices by dividing out the
left marginal on its support. This includes a proper support: the
operator on its complement is fixed to zero.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Transport
open Channel Matrix Center ClassicalSum ClassicalSum.Slice
open scoped Kronecker

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable (M : Blocks X Y)

abbrev Units (M : Blocks X Y) := Σ i, M.A i × M.A i

def space : Submodule ℂ (Op X) :=
  Submodule.span ℂ (Set.range (fun p : Units M => M.shared p.1 p.2.1 p.2.2))

def support := M.L.diagonal (fun _ => 1)

def reciprocal := M.L.diagonal (fun t => (M.leftWeight t)⁻¹)

omit [DecidableEq X] [DecidableEq Y] in
theorem total : support M = ∑ i, MatchedSpace.block M i := by
  unfold support MatchedSpace.block Frame.diagonal
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => by simp [ite_smul]

omit [DecidableEq X] [DecidableEq Y] in
theorem one_side : left M.rho * reciprocal M = support M := by
  rw [M.left_rho,reciprocal,Frame.diagonal_product,support]
  exact congrArg M.L.diagonal (funext fun i => mul_inv_cancel₀ (M.leftWeight_ne i))

omit [DecidableEq X] [DecidableEq Y] in
theorem normalize (i : Fin M.n) (a d : M.A i) :
    spectator M i a d * reciprocal M = (scalar M i d d)⁻¹ • M.shared i a d := by
  rw [spectator,reciprocal,Matrix.sum_mul,Blocks.shared,Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.smul_mul,Frame.mul_diagonal,smul_smul]
  have he : M.leftWeight ⟨i,d,b⟩ = scalar M i d d * (M.beta i).mass b := by
    simp only [Blocks.leftWeight,Slice.scalar,Amplitudes.mass]
    ring
  rw [he,_root_.mul_inv_rev,← mul_assoc,mul_inv_cancel₀ ((M.beta i).mass_ne_zero b),one_mul]

theorem normalized (E : Op Y) : contraction M.rho E * reciprocal M ∈ space M := by
  rw [expanded]
  simp only [Matrix.sum_mul,Matrix.smul_mul,normalize]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun a _ =>
    Submodule.sum_mem _ fun d _ => ?_
  refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_))
  exact Submodule.subset_span ⟨⟨i,a,d⟩,rfl⟩

theorem from_space {D : Op X} (h : D ∈ space M) :
    D * support M = D ∧ ∃ E, Push M.rho D E := by
  unfold space at h
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨⟨i,a,d⟩,rfl⟩ := h
    refine ⟨?_,_,shared M i a d⟩
    simp only [Blocks.shared,support,Matrix.sum_mul,Frame.mul_diagonal,one_smul]
  | zero =>
    refine ⟨Matrix.zero_mul _,0,(tests ..).mpr (fun Z => ?_)⟩
    rw [Matrix.zero_mul,Matrix.zero_mul]
    exact (map_zero (slicing M.rho)).symm
  | add D D' _ _ h h' =>
    obtain ⟨r,E,g⟩ := h
    obtain ⟨r',E',g'⟩ := h'
    refine ⟨by rw [Matrix.add_mul,r,r'],E+E',(tests ..).mpr (fun Z => ?_)⟩
    rw [Matrix.add_mul,Matrix.add_mul,(tests ..).mp g Z,(tests ..).mp g' Z]
    exact (map_add (slicing M.rho) _ _).symm
  | smul c D _ h =>
    obtain ⟨r,E,g⟩ := h
    refine ⟨by rw [Matrix.smul_mul,r],c • E,(tests ..).mpr (fun Z => ?_)⟩
    rw [Matrix.smul_mul,Matrix.smul_mul,(tests ..).mp g Z]
    exact (map_smul (slicing M.rho) _ _).symm

theorem equivalent (D : Op X) :
    D ∈ space M ↔ D * support M = D ∧ ∃ E, Push M.rho D E := by
  refine ⟨from_space M,?_⟩
  rintro ⟨hd,E,h⟩
  have s := (tests ..).mp h 1
  rw [Change.contraction_id,Matrix.mul_one] at s
  have z := normalized M E
  rwa [← s,Matrix.mul_assoc,one_side,hd] at z

theorem normalized_iff (D : Op X) :
    D ∈ space M ↔ ∃ E, contraction M.rho E * reciprocal M = D := by
  constructor
  · intro h
    obtain ⟨hd,E,g⟩ := from_space M h
    have s := (tests ..).mp g 1
    rw [Change.contraction_id,Matrix.mul_one] at s
    exact ⟨E,by rw [← s,Matrix.mul_assoc,one_side,hd]⟩
  · rintro ⟨E,rfl⟩
    exact normalized M E

end Holant.Pauli.Transport
