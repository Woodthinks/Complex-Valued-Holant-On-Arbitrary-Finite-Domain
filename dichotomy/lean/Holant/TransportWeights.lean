import Holant.TransportSpan
import Holant.TransportCard
import Holant.RegularCycles

/-!
# Synchronized weights from partial isometries on paths

The vectors r are the evaluations on the centered weight spaces.
A nonzero joint mode must be detected at another port. Projection of
a point evaluation to such a mode then gives equal tests at both ports.
-/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration.Regular
open LinearMap Module Physical Transport
open scoped RealInnerProductSpace Classical

variable {C W D K : Type} {I : W → Type} [Field K]
    {E : C → Type} [∀ a, NormedAddCommGroup (E a)]
    [∀ a, InnerProductSpace ℝ (E a)] [∀ a, FiniteDimensional ℝ (E a)]
    (pin : (Σ v, I v) ≃ C × Bool) (p : C → D → D) (f : Input K D I)
    (S : Transport.System E) (r : ∀ c, D → E c)

def Match (v : W) (j k : I v) (T : E (edge pin v j) →ₗ[ℝ] E (edge pin v k)) :=
  ∀ (x : Rows f v) y, ⟪r (edge pin v j) (x.1 j),adjoint T y⟫ =
    ⟪r (edge pin v k) (x.1 k),T (adjoint T y)⟫

structure Transports : Prop where
  labels : ∀ c i j, r c i = r c j ↔ p c i = p c j
  total : ∀ c x y, (∀ i, ⟪r c i,x⟫ = ⟪r c i,y⟫) → x = y
  attained : ∀ v j i, ∃ x : Rows f v, r (edge pin v j) i = r (edge pin v j) (x.1 j)
  shared : ∀ v j (x : E (edge pin v j)), x ≠ 0 →
    ∃ (k : I v) (T : E (edge pin v j) →ₗ[ℝ] E (edge pin v k)),
      k ≠ j ∧ S.route T ∧ T x ≠ 0 ∧ Match pin f r v j k T

def detect (c : C) (a : S.Probe (r c)) (i : D) := ⟪r c i,a.1⟫

variable {pin p f S r} (h : Transports pin p f S r)
include h

theorem Transports.separate : Tests p (detect S r) := by
  intro c i j
  rw [← h.labels c i j]
  constructor
  · intro he
    apply Transport.System.recover (S := S)
    intro x hx
    exact he ⟨x,hx.elim (fun u => ⟨i,u⟩) (fun u => ⟨j,u⟩)⟩
  intro he a
  simp only [detect,he]

theorem Transports.inj (v : W) (j : I v) :
    Function.Injective (pull pin f (detect S r) v j) := by
  intro a b e
  apply Subtype.ext
  apply h.total
  intro i
  obtain ⟨x,hx⟩ := h.attained v j i
  rw [hx]
  exact congrFun e x

theorem Transports.repeated : Repeated pin f (detect S r) := by
  intro v j a
  obtain ⟨i,hi⟩ := a.2
  obtain ⟨k,T,hk,ht,hn,hm⟩ := h.shared v j a.1 hi.ne
  obtain ⟨x,hx⟩ := h.attained v j i
  have hh := hi.map (u := r (edge pin v k) (x.1 k)) ht hn (by rw [hx]; exact hm x)
  refine ⟨k,⟨T a.1,x.1 k,hh⟩,hk,funext fun y => ?_⟩
  have ex := hm y (T a.1)
  rw [hi.joint.fix ht hn] at ex
  exact ex.symm

variable [Fintype C] [Fintype D] [∀ v, Fintype (I v)]

theorem Transports.cover {k d : ℕ} (hk : ∀ v, Fintype.card (I v) ≤ k)
    (hd : ∀ c, finrank ℝ (E c) ≤ d) :
    ∃ (Γ : Type) (_ : _root_.Group Γ) (_ : Fintype Γ) (σ : C × Bool → Γ),
      Fintype.card Γ = (max 2 k * (Fintype.card D * d)).factorial ∧
      Graded (pinUp pin σ) (fun c => p c.2) (copies Γ f) := by
  apply tests_cover pin p f (detect S r) h.separate
    (cycles_of_repeated pin f (detect S r) h.inj h.repeated) _ hk
  intro c
  exact (S.probes_card (r c)).trans (Nat.mul_le_mul_left _ (hd c))

end Holant.Channel.Filtration.Regular
