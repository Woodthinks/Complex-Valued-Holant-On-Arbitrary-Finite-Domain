import Holant.MachineTransitionPrimalRank

/-! The one-line bond test is unchanged by an injective field
extension, so the machine field and the joint overfield agree. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Transfer.OneLine
open Matrix
open scoped Classical

variable {A B K L : Type} [Field K] [Field L] (ι : K →+* L)

theorem map_iff (F : Matrix (A × A) B K) : OneLine (F.map ι) ↔ OneLine F := by
  constructor
  · rintro ⟨nonzero,minors⟩
    refine ⟨?_,?_⟩
    · intro zero
      apply nonzero
      rw [zero,Matrix.map_zero _ (map_zero ι)]
    · intro i j a b
      apply ι.injective
      simpa only [map_mul,Matrix.map_apply] using minors i j a b
  · rintro ⟨nonzero,minors⟩
    refine ⟨?_,?_⟩
    · intro zero
      apply nonzero
      ext i j
      apply ι.injective
      exact (congrFun (congrFun zero i) j).trans (map_zero ι).symm
    · intro i j a b
      simpa only [map_mul,Matrix.map_apply] using congrArg ι (minors i j a b)

theorem of_outer {F : Matrix (A × A) B K} (u : A × A → K) (v : B → K)
    (nonzero : F ≠ 0) (factor : ∀ i j,F i j = u i * v j) : OneLine F := by
  refine ⟨nonzero,?_⟩
  intro i j a b
  simp only [factor]
  ring

end Holant.Oracle.Transfer.OneLine
