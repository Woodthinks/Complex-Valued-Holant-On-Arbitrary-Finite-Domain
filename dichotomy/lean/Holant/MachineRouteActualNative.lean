import Holant.MachineRouteTerminalModel
import Holant.MachineRouteRegroupedSupport
import Holant.ClassicalRoutePoweredNumbered

/-! The native model of an actual prefix tests the coefficient
product of that route. It can use an overfield and different native
spin dimensions on different returning routes. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Oracle.Transfer.Actual

open Matrix Tour ClassicalSum.Cycle Oracle.Chart.Transfer
open scoped Classical

variable {X I Ω K L : Type} {n b d : ℕ} [Fintype Ω] [Field K] [Field L]
  {D : Local X I n b d K} {G : Guide n b} {x : X} {P : Pairing n}
  {M : End n → Matrix (Fin d) (Fin d) K}
  (A : Actual D G x P M) (e : Fin d ≃ Ω × Ω)

def unnumberedReturn (p : Tour.Path n) : MapOn (Ω × Ω) K :=
  (A.returnMap p).submatrix (e.symm.prodCongr e.symm) (e.symm.prodCongr e.symm)

theorem partialTrace_unnumberedReturn (j : K →+* L) (p : Tour.Path n) :
    partialTrace (regroupMap ((A.unnumberedReturn e p).map j)) ≠ 0 ↔
      partialTrace ((A.returnMap p).submatrix (numberedRegroup e) (numberedRegroup e)) ≠ 0 := by
  have reindex : (A.unnumberedReturn e p).submatrix (e.prodCongr e) (e.prodCongr e) = A.returnMap p := by
    ext ⟨i,j⟩ ⟨a,b⟩
    simp only [unnumberedReturn,Matrix.submatrix_apply,Equiv.prodCongr_apply,Prod.map_apply,Equiv.symm_apply_apply]
  have map_eq : partialTrace (regroupMap ((A.unnumberedReturn e p).map j)) =
      (partialTrace (regroupMap (A.unnumberedReturn e p))).map j := by
    ext a b
    simp only [partialTrace,regroupMap,Matrix.map_apply,Matrix.submatrix_apply,Matrix.of_apply,map_sum]
  rw [map_eq]
  have hmap : (partialTrace (regroupMap (A.unnumberedReturn e p))).map j ≠ 0 ↔
      partialTrace (regroupMap (A.unnumberedReturn e p)) ≠ 0 :=
    not_congr ⟨fun h => Matrix.ext fun i k => j.injective (by
      simpa only [Matrix.map_apply,Matrix.zero_apply,map_zero] using congrFun (congrFun h i) k),
      fun h => by rw [h,Matrix.map_zero _ (map_zero _)]⟩
  refine hmap.trans ?_
  rw [← numbered_regroup_test e,reindex]

theorem nativeTrace_of_returns (j : K →+* L)
    (model : ∀ p : Tour.Path n, p.Proper → G.Permits p → ClosedNativeReturn ((A.unnumberedReturn e p).map j))
    (pure : ∀ p q f, (model p q f).pureReturn ↔ ∀ i, A.pureAt p i)
    (trace : ∀ p q f, (∀ i, A.pureAt p i) → (letI := (model p q f).spinFinite
      (model p q f).M.trace ≠ 0 ↔ (List.ofFn (A.coefficients p)).prod.trace ≠ 0)) :
    A.NativeTrace (numberedRegroup e) := by
  intro p q f
  refine (A.partialTrace_unnumberedReturn e j p).symm.trans ((model p q f).test.trans ?_)
  constructor
  · intro h v
    exact (trace p q f v).mp (h ((pure p q f).mpr v))
  · intro h v
    have u := (pure p q f).mp v
    exact (trace p q f u).mpr (h u)

end Holant.Oracle.Transfer.Actual
