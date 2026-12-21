import Framework.FilledMenu
import Framework.RawInstances
import Framework.TwoColorings

/-! A common coloring produces a factor of two per connected component. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Filling
open Plans SignLayer OddLift

variable {D R Q V E : Type} [Fintype D] [Fintype R] [Fintype Q]
variable [DecidableEq D] [DecidableEq R] [DecidableEq Q]
variable (F : Alphabet D) (t : Tags F → ℕ) (e : Index (Option D) R ≃ Q)

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

theorem emit {l : V → Tags F} (w : Layout (degrees F t) l E) {s : V → Bool} (h : Colored w s) :
    ∃ (H : Instance (target F t e)) (c : ℕ), H.size=Fintype.card V+Fintype.card E ∧
      c ≤ Fintype.card V ∧ Holant.partition H=
        (2:ℂ)^c * (wiring w).eval (weights (raw F.table) t) Empty.elim := by
  obtain ⟨G,k⟩ := encode w (signed F t e) (order F)
  refine ⟨listInstance (target F t e) G,_,rfl,bound (wiring w),?_⟩
  refine (list_value (target F t e) G).trans ?_
  refine k.trans ?_
  refine (evaluate (wiring w) e (weights (raw F.table) t)).trans ?_
  rw [SignLayer.count _ (proper h),Nat.cast_pow,Nat.cast_ofNat]

end Holant.Framework.Filling
