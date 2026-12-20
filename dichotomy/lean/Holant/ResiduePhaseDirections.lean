import Holant.ResiduePhaseLattice
import Holant.ChannelFlagOrderLinear

/-! A single toral shift at all vertices realizes the reductions of every
native factor. Its rational linearity keeps it in the allowed direction
space at every port. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Many.Restart.EmpiricalScan.NormalModel
open Matrix Channel Pauli Cook.Directed Descent Channel.Filtration
open Channel.Filtration.ReplayOp
open scoped Classical
variable {C D W k : Type} {I : W → Type} [Field k] [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype W] [DecidableEq W]
  [∀ w,Fintype (I w)] [∀ w,DecidableEq (I w)]
  {pin : (Σ u,I u) ≃ C × Bool} {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ}
  {E : Set ℂ} {y : Physical.Input k D I} (n : NormalModel pin b M L E y)

def nativeLog (p : Σ w,I w) (l : D) : ℂ :=
  ((n.nativeMagnitude p).val l : ℂ) + ((-((n.phase p.1 p.2).val l) : ℝ) : ℂ) * Complex.I

theorem exp_nativeLog (p : Σ w,I w) (l : D) :
    Complex.exp (n.nativeLog p l) = n.nativeFactor p l := by
  rw [nativeLog,Complex.exp_add,n.nativeFactor_formula,Complex.ofReal_exp]
  rfl

def Angular (u : ∀ w,Local.Directions (n.scan.r.localDirections w)) : Prop :=
  ∀ (w : W) (i : I w) (l : D), ∃ a : k,a ≠ 0 ∧
    n.place.ReadsScalar (n.nativeFactor ⟨w,i⟩ l) a ∧
    n.place.ReadsScalar (angleUnit ((u w i).val l)) a

private def phaseLinear (P : ℂ →ₗ[ℚ] ℝ) (a : ℂ) : ℝ →ₗ[ℚ] ℝ :=
  AddMonoidHom.toRatLinearMap {
    toFun x := P ((x : ℂ) * a)
    map_zero' := by simp
    map_add' := by intro x y; simp [add_mul] }

theorem has_angular_shift_of_separator
    (sep : ∃ e : ℂ,n.place.ReadsScalar e 1 ∧ n.place.ReadsScalar (star e) 0) :
    ∃ u,n.Angular u := by
  let idx := (Σ w,I w) × D
  let z : idx → ℂ := fun i => n.nativeLog i.1 i.2
  have good (x : ℂ) (hx : x ∈ Set.range z) : Good n.place (Complex.exp x) := by
    obtain ⟨i,rfl⟩ := hx
    rw [show z i = n.nativeLog i.1 i.2 from rfl,n.exp_nativeLog]
    exact n.nativeFactor_good _ _
  obtain ⟨P,hP⟩ := Place.coherent_on_finite sep (Set.finite_range z) good
  let w := fun s i => n.nativeMagnitude ⟨s,i⟩
  let u : ∀ s,Local.Directions (n.scan.r.localDirections s) :=
    fun s i => ⟨fun l => P (n.nativeLog ⟨s,i⟩ l), by
      have first := n.scan.r.linear_direction (w s) i (phaseLinear P 1)
      have second := n.scan.r.linear_direction (-n.phase s) i (phaseLinear P Complex.I)
      have both := (n.scan.r.localDirections s i).add_mem first second
      suffices (fun l => P (n.nativeLog ⟨s,i⟩ l)) =
          (phaseLinear P 1) ∘ (w s i).val + (phaseLinear P Complex.I) ∘ ((-n.phase s) i).val by
        rw [this]
        exact both
      funext l
      change P (_ + _) = P (((w s i).val l : ℂ) * 1) +
        P (((-((n.phase s i).val l) : ℝ) : ℂ) * Complex.I)
      rw [map_add,mul_one]⟩
  refine ⟨u,fun s i l => ?_⟩
  have h := hP (n.nativeLog ⟨s,i⟩ l) ⟨(⟨s,i⟩,l),rfl⟩
  obtain ⟨a,ha,hx,hy⟩ := h
  rw [n.exp_nativeLog] at hx
  exact ⟨a,ha,hx,hy⟩

end Holant.Many.Restart.EmpiricalScan.NormalModel
