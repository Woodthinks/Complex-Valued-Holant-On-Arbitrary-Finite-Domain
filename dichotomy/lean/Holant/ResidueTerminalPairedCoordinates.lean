import Holant.ResidueTerminalBookFlatDensity
import Holant.MachineRouteIntegralPairCut
import Holant.MachineRouteBondLine

/-! A paired physical coordinate exposes a nonzero pivot and all cross identities. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section

namespace Holant.Oracle.Modular.UniformNormalMenus.NormalBook
open Matrix Channel Pauli Cook.Directed Descent Channel.Filtration Many.Restart
  Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed Change
  Oracle.Chart.Weyl Oracle.Transfer
open Channel.Filtration.ReplayOp
open scoped Classical

theorem paired_coordinates {I : Type} [Fintype I] [DecidableEq I]
    {A : I → Type} [∀ p,Fintype (A p)] [∀ p,DecidableEq (A p)] [∀ p,Nonempty (A p)]
    {i j : I} (different : i ≠ j)
    {w : Config A → ℂ} (Q : Change.Paired w i j) :
    ∃ base : Config A,Q.W (base i) (base j) ≠ 0 ∧
      ∀ x y,(∀ k,k ≠ i → k ≠ j → x k = y k) →
        w x * Q.W (y i) (y j) = w y * Q.W (x i) (x j) := by
  have pairLive : Q.W ≠ 0 := by
    intro zero
    have h := Q.inv
    rw [zero] at h
    exact not_isUnit_zero h
  obtain ⟨u,w₀,huw⟩ : ∃ u w,Q.W u w ≠ 0 := by
    by_contra no
    apply pairLive
    ext u w
    exact not_not.mp (fun nz => no ⟨u,w,nz⟩)
  let base : Config A :=
    (pairWord (D := A) i j different).symm ((u,w₀),Classical.arbitrary _)
  have basePair : base i = u ∧ base j = w₀ := by
    obtain ⟨a,b,_⟩ := pairWord_coordinates (D := A) i j different u w₀ (Classical.arbitrary _)
    exact ⟨a,b⟩
  have cut : ∀ x y,(∀ k,k ≠ i → k ≠ j → x k = y k) →
      w x * Q.W (y i) (y j) =
        w y * Q.W (x i) (x j) := by
    intro x y same
    rw [Q.value x,Q.value y]
    have rest : (Change.Bundle.view A ({i,j}ᶜ)).read x =
        (Change.Bundle.view A ({i,j}ᶜ)).read y := by
      funext k
      have ne : k.val ≠ i ∧ k.val ≠ j := by simpa using k.property
      exact same k.val ne.1 ne.2
    rw [rest]
    ring
  exact ⟨base,by rw [basePair.1,basePair.2]; exact huw,cut⟩

end Holant.Oracle.Modular.UniformNormalMenus.NormalBook
