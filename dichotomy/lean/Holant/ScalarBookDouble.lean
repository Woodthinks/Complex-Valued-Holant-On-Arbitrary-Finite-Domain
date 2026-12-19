import Holant.ScalarBookDisplay
import Holant.ScalarIdentical

/-! The local phase-probe graph contains the given tensor and its adjoint.
The physical sector resolutions and branch marginals are paired by transpose. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

namespace Holant.Pauli.Assembly
open Matrix Change Cook.Directed
open scoped Classical

variable {C D E : Type} [Fintype C] [DecidableEq C] [Fintype D] [Fintype E] [DecidableEq E]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  (Q : E → Placement C D D) {f : (E → D) → ℂ}

theorem Available.adjoint_tensor (h : Available Q S f) :
    Available (fun e => (Q e).dual) S (star f) := by
  have he : array (fun e => (Q e).dual) (star f) = array Q f := by
    ext x y
    have hconfig (x y : State (ports Q Finset.univ) D) :
        config (fun e => (Q e).dual) x y = config Q y x := by
      funext e
      exact congrArg (Q e).basis ((Q e).exit_flip _ _)
    change star (f (config (fun e => (Q e).dual) x y)) *
      star (star (f (config (fun e => (Q e).dual) y x))) =
        f (config Q x y) * star (f (config Q y x))
    rw [hconfig x y,hconfig y x,star_star,mul_comm]
  rwa [Available,he]

end Holant.Pauli.Assembly

namespace Holant.PhaseFlow.Local
open Matrix Channel Pauli Pauli.Change
open Cook.Directed Many.Local
open scoped Classical

variable {E D X C : Type} [Fintype E] [DecidableEq E]
  [Fintype D] [DecidableEq D] [Nonempty D] {L : E → Type}

def doublePin (E : Type) : (Σ _ : Bool,E) ≃ E × Bool :=
  (Equiv.sigmaEquivProd Bool E).trans (Equiv.prodComm Bool E)

def adjointCopy {A : Type} [Star A] (f : A) (b : Bool) : A :=
  if b then star f else f

omit [DecidableEq D] in
theorem reduced_star (f : (E → D) → ℂ) (i : E) :
    reduced (star f) (Change.Bundle.one (fun _ : E => D) i) =
      (reduced f (Change.Bundle.one (fun _ : E => D) i))ᵀ := by
  let A := Change.Bundle.one (fun _ : E => D) i
  let B := Change.Bundle.view (fun _ : E => D) ({i}ᶜ)
  ext x y
  rw [Matrix.transpose_apply,reduced_entry _ A B rfl,reduced_entry _ A B rfl]
  exact Finset.sum_congr rfl (fun _ _ => by simp [mul_comm])

variable (a : ∀ e, X → L e) (M : ∀ e, L e → Op D) (f : (E → D) → ℂ)
  (g : X → (E → D) → ℂ)

def doubleBranches (hM : ∀ e j, (M e j)ᴴ = M e j)
    (hfilter : ∀ x, g x = kron (fun e => M e (a e x)) *ᵥ f)
    (hlive : ∀ x, g x ≠ 0)
    (huniform : ∀ x i, ∃ c : ℂ, c ≠ 0 ∧
      reduced (g x) (Change.Bundle.one (fun _ : E => D) i) = c • M i (a i x)) :
    (double a).Branches (doublePin E) M (adjointCopy f) (fun b x => adjointCopy (g x) b) where
  K b x e := orient (M e (a e x)) b
  fitted x q := by cases q with | mk b e => cases b <;> rfl
  filter b x := by
    cases b with
    | false => exact hfilter x
    | true =>
      change star (g x) = kron (fun e => (M e (a e x))ᵀ) *ᵥ star f
      rw [hfilter]
      ext y
      simp only [Matrix.mulVec,dotProduct,Pi.star_apply,star_sum,star_mul',kron,
        Matrix.of_apply,Matrix.transpose_apply,star_prod]
      exact Finset.sum_congr rfl fun z _ => congrArg (· * star (f z))
        (Finset.prod_congr rfl fun e _ => congrFun (congrFun (hM e (a e x)) (z e)) (y e))
  live b x := by
    cases b with
    | false => exact hlive x
    | true => exact star_ne_zero.mpr (hlive x)
  uniform b x i := by
    obtain ⟨c,hc,h⟩ := huniform x i
    cases b with
    | false => exact ⟨c,hc,h⟩
    | true =>
      exact ⟨c,hc,by
        change reduced (star (g x)) _ = c • (M i (a i x))ᵀ
        rw [reduced_star,h,Matrix.transpose_smul]⟩

omit [Fintype E] [DecidableEq E] [Fintype D] [DecidableEq D] [Nonempty D] in
theorem double_tied (Q : E → Placement C D D) :
    Tied (doublePin E) Q (fun b e => if b then (Q e).dual else Q e) := by
  rintro ⟨b,e⟩
  cases b with
  | false => exact ⟨fun _ => Equiv.refl _,fun _ _ => rfl⟩
  | true =>
    exact ⟨fun _ => Equiv.refl _,fun x y => congrArg (Q e).basis ((Q e).exit_flip x y)⟩

omit [DecidableEq D] [Nonempty D] in
theorem double_phases {k : Type} [Field k] {ν : Descent.Place k}
    (phase : X → Unit ν) (z : X → (E → D) → ℂ)
    (h : ∀ x, g x = (phase x).read • z x) (b : Bool) (x : X) :
    adjointCopy (g x) b =
      (signed phase ⟨b,x⟩).read • adjointCopy (z x) b := by
  cases b with
  | false => exact h x
  | true =>
    have hstar : star (phase x).read = (-phase x).read := by
      rw [Unit.read_neg]
      apply mul_right_cancel₀ (Unit.nonzero (phase x))
      rw [inv_mul_cancel₀ (Unit.nonzero (phase x))]
      exact (phase x).phase.1
    change star (g x) = (-phase x).read • star (z x)
    rw [h,star_smul,hstar]

end Holant.PhaseFlow.Local
