import Holant.MachineFibreAxisVisit
import Holant.MachineFibreDirectedFrame

/-! A retained matrix is exactly the framed coefficient of a paired tensor, in either order. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 50000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Matrix Channel Change
open scoped Classical

variable {R : Type} [Fintype R] [DecidableEq R] {Y : R → Type}
    [∀ i,Fintype (Y i)] [∀ i,Nonempty (Y i)] [∀ i,DecidableEq (Y i)]
    {k : Type} [Field k] (ν : Descent.Place k)
    {E : Type} (z : Config Y → ℂ) (L : ∀ i,Matrix (Y i) (Y i) ℂ)

set_option maxHeartbeats 50000 in
def FramedReading (i j : R) (l : E ≃ Y i) (r : E ≃ Y j) (N : Matrix E E k) : Prop :=
  ∀ (c : ℂ),c ≠ 0 → ∀ P : Change.Paired (c • z) i j,
    Channel.Filtration.Link.Reads ν.A.subtype ν.reduce
      ((L i * P.W * (L j)ᵀ).submatrix l r) N

set_option maxHeartbeats 50000 in
theorem directed_frame_read (c : ℂ) (a : Config Y) (nz : (c • z) a ≠ 0)
    (d : Change.Ready (c • z)) (Q : d.Family) (p : d.Pairs)
    (M : ∀ b : Bool,Matrix (Y (d.tip p b)) (Y (d.tip p (!b))) ℂ)
    (first : M false = Change.Ready.Retained.moved Q L p)
    (last : M true = (M false)ᵀ) (b : Bool)
    (l : E ≃ Y (d.tip p b)) (r : E ≃ Y (d.tip p (!b))) (N : Matrix E E k)
    (read : FramedReading ν z L (d.tip p b) (d.tip p (!b)) l r N) :
    Channel.Filtration.Link.Reads ν.A.subtype ν.reduce ((M b).submatrix l r) N := by
  have hc : c ≠ 0 := by
    intro dead
    rw [dead,zero_smul] at nz
    exact nz rfl
  obtain ⟨P,eq⟩ := directed_frame d Q L p M first last b
  rw [eq]
  exact read c hc P

end Holant.Pauli.Sites.Selection.Plan.Viewed
