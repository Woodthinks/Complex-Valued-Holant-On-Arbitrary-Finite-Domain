import Framework.FieldOutputs
import Framework.Basis
import Framework.Cone

/-! The affine cube example, including the exact number of classes,
its row, its column and the first witness in the ordinary gadget model. -/
set_option autoImplicit false
set_option maxHeartbeats 870000
noncomputable section
namespace Holant.Framework
open Matrix Structure
open scoped ComplexConjugate
variable {D : Type} [Field D] [Fintype D] [DecidableEq D] {ψ : AddChar D ℂ}

namespace Weyl
def orbit (ψ : AddChar D ℂ) (u : D × D) := scalarOrbit (W ψ u.1 u.2)

theorem distinct (h : ψ.IsPrimitive) : Function.Injective (orbit ψ) := by
  intro u v g
  obtain ⟨c,k,e⟩ := scalarOrbit_eq_iff.mp g
  let B := system h
  have a : B.coeff (c • B.L u) u=B.coeff ((1 : ℂ) • B.L v) u := by
    rw [one_smul]
    exact congrArg (fun M => B.coeff M u) e
  rw [B.coeff_line,B.coeff_line,ite_eq_left rfl] at a
  by_contra t
  rw [ite_eq_right (Ne.symm t)] at a
  exact k a

theorem count (h : ψ.IsPrimitive) :
    (Set.range (orbit ψ)).ncard = Fintype.card D ^ 2 := by
  rw [Set.ncard_range_of_injective (distinct h),Nat.card_eq_fintype_card,
    Fintype.card_prod,sq]

theorem unit (ψ : AddChar D ℂ) (a b : D) : IsUnit (W ψ a b) :=
  isUnit_iff_exists_inv.mpr ⟨_,inverse ψ a b⟩
end Weyl

namespace BinaryCode
variable [CharP D 2] (ψ : AddChar D ℂ)

theorem classes : ordinaryClasses (field ψ) = Set.range (Weyl.orbit ψ) := by
  ext U
  constructor
  · rintro ⟨M,⟨m,k⟩,rfl⟩
    have n : M ≠ 0 := fun z => k (by rw [z,det_zero])
    obtain ⟨a,b,c,nz,e⟩ := exact_directions ψ _ m n
    exact ⟨(a,b),scalarOrbit_eq_iff.mpr ⟨c,nz,e.symm⟩⟩
  · rintro ⟨⟨a,b⟩,rfl⟩
    exact ⟨_,⟨supplied ψ a b,isUnit_iff_ne_zero.mp
      ((Matrix.isUnit_iff_isUnit_det _).mp (Weyl.unit ψ a b))⟩,rfl⟩

theorem cell : ClassifiedAt (field ψ) (.F0,.H) (some 8) := by
  have fin : (ordinaryClasses (field ψ)).Finite := by
    rw [classes]; exact Set.finite_range _
  refine ⟨⟨⟨fin,?_⟩,⟨8,by decide,field_first ψ⟩⟩,field_first ψ⟩
  rw [← Rows.one_wire_boundary]
  intro M h
  by_cases e : M=0
  · rw [e];exact Rows.zero_mem _
  rw [Rows.finite_boundary (by rw [Rows.one_wire_classes];exact fin) e,
    Rows.one_wire_classes,classes]
  obtain ⟨a,b,c,nz,g⟩ := exact_directions ψ _ h e
  exact Set.mem_sUnion.mpr ⟨_,⟨(a,b),rfl⟩,⟨c,nz,g.symm⟩⟩

theorem pauli_cube (D : Type) [Field D] [Fintype D] [DecidableEq D] [CharP D 2] :
    ∃ (ψ : AddChar D ℂ) (F : Alphabet D), ψ.IsPrimitive ∧
      (∀ i x, conj (F.entry i x) = F.entry i x) ∧
      ordinaryClasses F = Set.range (Weyl.orbit ψ) ∧
      (ordinaryClasses F).ncard=Fintype.card D^2 ∧
      (∀ M ∈ ordinary F, M ≠ 0 → ∃ a b : D, ∃ c : ℂ, c ≠ 0 ∧ M=c • Weyl.W ψ a b) ∧
      (∃ i, F.arity i=8 ∧ Indecomposable (F.entry i)) ∧
      ClassifiedAt F (.F0,.H) (some 8) := by
  obtain ⟨ψ,h⟩ := Weyl.character D
  exact ⟨ψ,field ψ,h,field_real ψ,classes ψ,by rw [classes,Weyl.count h],
    exact_directions ψ,large_input ψ,cell ψ⟩
end BinaryCode
end Holant.Framework
