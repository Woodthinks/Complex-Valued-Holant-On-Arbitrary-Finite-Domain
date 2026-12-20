import Holant.ScalarCoverVertexTensor
import Holant.MachinePureRetained

/-! A retained row has the same eigenvalue as a full row when all
omitted coordinates are paired and carry identity actions. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Change.Ready.Retained
open Matrix Oracle.Chart Bundle
open scoped Classical

variable {I K E : Type} [Fintype I] [DecidableEq I] {D : I → Type}
  [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)] [∀ i,Nonempty (D i)]
  [Field K] {s : Finset I} {f : Config D → ℂ} {h : Ready f}

theorem paired_eigenvalue (r : h.Retained s)
    (M : ∀ i,Matrix (D i) (D i) K) (idle : ∀ i,i ∉ s → M i = 1)
    (source : Config D → K) (reg : Slice D s → K) (φ : E → K)
    (P : ∀ j : h.LeftOut s,Matrix (D j.val.val.1) (D j.val.val.2) E)
    (factor : ∀ z, source z = reg (fun i => z i.val) *
      ∏ j : h.LeftOut s,φ (P j (z j.val.val.1) (z j.val.val.2)))
    (nz : source ≠ 0) (c : K) :
    Weyl.kron M *ᵥ source = c • source ↔
      Weyl.kron (fun i : s => M i.val) *ᵥ reg = c • reg := by
  let rest (x : Slice D sᶜ) :=
    ∏ j : h.LeftOut s, φ (P j (x (r.endAt j false)) (x (r.endAt j true)))
  exact retain_eigenvalue s M idle source reg rest factor nz c

end Holant.Pauli.Change.Ready.Retained
