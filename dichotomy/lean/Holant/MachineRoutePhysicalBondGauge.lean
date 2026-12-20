import Holant.MachineRouteBondLine
import Holant.MachineRouteNonbondGauge

/-! Physical paired cuts and physical non-pair dual densities give the
same OneLine decision in the searched residue frame. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Oracle.Chart.Weyl
open Matrix Pauli.Change Oracle.Transfer
open scoped Classical

variable {I J K : Type} [Fintype I] [DecidableEq I] [Field J] [Field K]
  {D : I → Type} [∀ i,Fintype (D i)] [∀ i,Nonempty (D i)]
  (i j : I) (different : i ≠ j) (align : D i ≃ D j)
  (ι : J →+* K) (f : Config D → K) (g : Config D → J)
  (U V : ∀ t,Matrix (D t) (D t) K) (scale : K) (scaleLive : scale ≠ 0)
  (uv : ∀ t,U t * V t = 1) (vu : ∀ t,V t * U t = 1)
  (change : ι ∘ g = scale • (kron U *ᵥ f))
  (bond : Prop) (P : Matrix (D i) (D i) J)

include scaleLive uv vu change in
/-- The dual density is formed before the product gauge, in the same
residue field as the physical row. -/
theorem physical_bond_iff_gauged_line
    (positive : bond → P.trace ≠ 1)
    (dimension : P.trace ≠ 1 → 1 < Fintype.card (D i))
    (pair : bond → ∃ (M : Matrix (D i) (D j) K) (base : Config D),
      M (base i) (base j) ≠ 0 ∧
      ∀ x y,(∀ t,t ≠ i → t ≠ j → x t = y t) →
        f x * M (y i) (y j) = f y * M (x i) (x j))
    (live : bond → g ≠ 0)
    (product : ¬bond → P.trace ≠ 1 → ∃ (dual : Config D → K) (scalar : K),scalar ≠ 0 ∧
      Matrix.of (flattenPair i j different (f := fun _ : Unit => f) align ()) *
        flattenPairDual i j different align dual = scalar •
          (1 : Matrix (D i × D i) (D i × D i) K)) :
    (P.trace ≠ 1 ∧ OneLine (Matrix.of (flattenPair i j different
      (f := fun _ : Unit => g) align ()))) ↔ bond := by
  constructor
  · rintro ⟨trace,line⟩
    by_contra notBond
    obtain ⟨dual,scalar,scalarLive,density⟩ := product notBond trace
    have transferred := (OneLine.map_iff ι _).mpr line
    have flatten : (Matrix.of (flattenPair i j different (f := fun _ : Unit => g) align ())).map ι =
        Matrix.of (flattenPair i j different (f := fun _ : Unit => ι ∘ g) align ()) := by
      ext a z
      rfl
    rw [flatten,change] at transferred
    exact nonbond_gauge_not_oneLine i j different align U V scale scalar scaleLive scalarLive uv vu
      f dual density (dimension trace) transferred
  · intro yes
    refine ⟨positive yes,?_⟩
    apply (OneLine.map_iff ι _).mp
    have flatten : (Matrix.of (flattenPair i j different (f := fun _ : Unit => g) align ())).map ι =
        Matrix.of (flattenPair i j different (f := fun _ : Unit => ι ∘ g) align ()) := by
      ext a z
      rfl
    rw [flatten,change]
    obtain ⟨M,base,pivot,cut⟩ := pair yes
    apply oneLine_of_pair_cut i j different align U f _ M base pivot cut ⟨scale,rfl⟩
    intro zero
    apply live yes
    funext x
    apply ι.injective
    rw [← change] at zero
    exact (congrFun zero x).trans (_root_.map_zero ι).symm

end Holant.Oracle.Chart.Weyl
