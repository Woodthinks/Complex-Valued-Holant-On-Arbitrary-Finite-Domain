import Holant.ChannelFlagConjugate

/-!
# Geometric terminality over finite fields

Every witness over an algebraic closure uses finitely many field
elements. Applying descent over the field they generate proves
closedness under all geometric weight limits.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Packed

open Module Finset
open scoped Classical

variable {K C D : Type} [Field K] [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]


open Physical (Group)

namespace Powers

variable {k : Type} [Field k] [Algebra k K]

omit [Fintype C] [DecidableEq C] in
theorem matrix_inj {L : Type} [Field L] (φ : L →+* K) :
    Function.Injective (φ.mapMatrix : Matrix D D L →+* Matrix D D K) := by
  intro A B h
  ext i j
  exact φ.injective (congrArg (fun M : Matrix D D K => M i j) h)

omit [DecidableEq C] in
theorem defined_over [Normal k K] (g : Group K C D) :
    ∃ L : IntermediateField k K, FiniteDimensional k L ∧
      ∃ h : Group L C D, extend (algebraMap L K) h = g := by
  let u := fun t : C × Bool × D × D => Fiber.entry (g t.1) t.2.1 t.2.2.1 t.2.2.2
  let L := IntermediateField.adjoin k (Set.range u)
  have hf : FiniteDimensional k L :=
    IntermediateField.finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z
  let A := fun (c : C) (a : Bool) => Matrix.of fun i j : D =>
    (⟨u (c,a,i,j),IntermediateField.subset_adjoin k _ (Set.mem_range_self _)⟩ : L)
  let B := fun c => (A c true).transpose
  let φ := algebraMap L K
  have eA (c : C) : φ.mapMatrix (A c false) = (g c).val := rfl
  have eB (c : C) : φ.mapMatrix (B c) = (g c).inv := rfl
  let h : Group L C D := fun c => ⟨A c false,B c,
    matrix_inj φ (by rw [map_mul,eA,eB,Units.val_inv,map_one]),
    matrix_inj φ (by rw [map_mul,eB,eA,Units.inv_val,map_one])⟩
  exact ⟨L,hf,h,funext fun c => Units.ext (eA c)⟩

end Powers

variable {k : Type} [Field k] [Finite k] [Algebra k K] [Normal k K] [IsAlgClosed K]

theorem Closed.geometric {f : Tensor k C D} (hf : Closed f) :
    Closed (lift (algebraMap k K) f) := by
  intro g w h
  obtain ⟨L,hL,q,rfl⟩ := Powers.defined_over (k := k) g
  let _ : Finite L := Finite.of_injective (finBasis k L).equivFun (finBasis k L).equivFun.injective
  exact Powers.finite_test hf h


end Packed

end Holant.Channel.Filtration