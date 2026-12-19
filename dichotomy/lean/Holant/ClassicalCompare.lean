import Holant.ClassicalReader
import Holant.ChannelProduct

/-!
# Testing label multiplication with physical wires

Rebracket the ternary incidence tensor twice. Multiplication aligns the
sectors and a partial trace existentially sums the prospective product.
The multiplicity of the summand survives as a positive weight. No
division or individual choice of a label is needed.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel ClassicalSum
open scoped MatrixOrder ComplexOrder Kronecker

namespace Reader

open Register Mixing

variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
  {E : I → Op X}

def cube (E : I → Op X) (f : I → I → I → ℂ) :=
  controlled (pairLabels E) E (fun p => f p.1 p.2)

omit [Fintype X] [DecidableEq X] [DecidableEq I] in
theorem cube_entry (f : I → I → I → ℂ) (x y z u v w : X) :
    cube E f ((x,y),z) ((u,v),w) =
      ∑ i, ∑ j, ∑ k, f i j k * (E i x u * E j y v * E k z w) := by
  simp only [cube,controlled,pairLabels,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,Fintype.sum_prod_type,Matrix.kronecker_apply]

def swap12 (X : Type) : ((X × X) × X) ≃ ((X × X) × X) :=
  (Equiv.prodComm X X).prodCongr (Equiv.refl X)

omit [Fintype X] [DecidableEq X] [DecidableEq I] in
theorem cube_across (f : I → I → I → ℂ) :
    cube E (fun i j k => f i k j) =
      (cube E f).submatrix (across X X X) (across X X X) := by
  ext ⟨⟨x,y⟩,z⟩ ⟨⟨u,v⟩,w⟩
  change _ = cube E f ((x,z),y) ((u,w),v)
  rw [cube_entry,cube_entry]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [Fintype X] [DecidableEq X] [DecidableEq I] in
theorem cube_swap (f : I → I → I → ℂ) :
    cube E (fun i j k => f j i k) = (cube E f).submatrix (swap12 X) (swap12 X) := by
  ext ⟨⟨x,y⟩,z⟩ ⟨⟨u,v⟩,w⟩
  change _ = cube E f ((y,x),z) ((v,u),w)
  rw [cube_entry,cube_entry,Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

omit [Fintype X] [DecidableEq X] [DecidableEq I] in
theorem cube_as_control (f : I → I → I → ℂ) :
    cube E f = Register.control (pairLabels E)
      (fun p => Register.controlled E (f p.1 p.2)) := by
  ext ⟨⟨x,y⟩,z⟩ ⟨⟨u,v⟩,w⟩
  simp only [cube,controlled,Register.control,pairLabels,Register.controlled,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,Matrix.kronecker_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq I] in
theorem cube_mul (h : Resolution E) (f g : I → I → I → ℂ) :
    cube E f * cube E g = cube E (fun i j k => f i j k * g i j k) := by
  simp only [cube_as_control,h.pairs.control_mul,h.prod]
  rfl

omit [DecidableEq X] [DecidableEq I] in
theorem cube_trace (f : I → I → I → ℂ) :
    left (cube E f) = controlled E E (fun i j => ∑ k, trace (E k) * f i j k) := by
  simp only [cube,controlled,Fintype.sum_prod_type,left_sum,left_smul,left_tensor,smul_smul,
    Finset.sum_smul,pairLabels]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

def comparison (E : I → Op X) (f : I → I → I → ℂ) (i j : I) :=
  ∑ k, trace (E k) * (f i k j * f j k i)

variable {ι : Type} {β : ι → Type} {a : Tag β X} {Γ : TypedReturns β}

omit [DecidableEq I] in
theorem comparison_mem (h : Resolution E) (f : I → I → I → ℂ)
    (hf : cube E f ∈ Γ.gates ((a.pair a).pair a)) :
    controlled E E (comparison E f) ∈ Γ.gates (a.pair a) := by
  have hi : cube E (fun i j k => f i k j) ∈ Γ.gates ((a.pair a).pair a) := by
    rw [cube_across]
    exact Γ.order (across_layout _ _ _) _ hf
  have hj : cube E (fun i j k => f j k i) ∈ Γ.gates ((a.pair a).pair a) := by
    rw [cube_swap (fun i j k => f i k j)]
    exact Γ.order (.parallel (.swap _ _) (.same _)) _ hi
  have hp := Γ.trace _ (Γ.mul _ hi _ hj)
  rw [cube_mul h,cube_trace] at hp
  exact hp

omit [DecidableEq I] in
theorem comparison_nonnegative (h : Resolution E) {f : I → I → I → ℂ}
    (hf : ∀ i j k, 0 ≤ f i j k) (i j : I) : 0 ≤ comparison E f i j := by
  unfold comparison
  refine Finset.sum_nonneg fun k _ => mul_nonneg ?_ (mul_nonneg (hf _ _ _) (hf _ _ _))
  have ht := (Matrix.posSemidef_self_mul_conjTranspose (E k)).trace_nonneg
  rwa [h.adj,h.idem] at ht

def PassesOn (Γ : TypedReturns β) {X Y : Type} [Fintype X] [Fintype Y]
    (a : Tag β X) (b : Tag β Y) :=
  ∀ P ∈ Γ.gates (a.pair b), Pass P


end Reader

end Holant.Pauli

