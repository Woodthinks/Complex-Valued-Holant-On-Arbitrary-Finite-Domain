import Framework.ClosedEquivalence

/-! The identification is invertible in both directions. Preservation of all zero-boundary generators alone forces equality of closed evaluations. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Observed.Model


variable {k : ℕ} {r : Fin k → ℕ} {D L A : Type}
variable [Fintype D] [DecidableEq D] [Fintype L] [DecidableEq L]
variable (M : Model r D) (N : Model r L)

theorem enough (e : M.Q Empty ≃ₗ[ℂ] N.Q Empty)
    (t : ∀ G, e (M.state G)=N.state G) : M.Agrees N := by
  intro G
  apply smul_left_injective ℂ (N.distinct)
  dsimp only
  rw [← t,← map_smul,← M.scalar_state,t,t,← N.scalar_state]

def Equivalent : Prop :=
  ∀ (B : Type) [Fintype B] [DecidableEq B],
    ∃! e : M.Q B ≃ₗ[ℂ] N.Q B, ∀ G, e (M.state G)=N.state G

theorem isomorphism : M.Agrees N ↔ M.Equivalent N := by
  constructor
  · intro h B _ _
    exact ⟨exchange M N h B,exchange_state M N h,unique M N h⟩
  intro h
  obtain ⟨e,k,_⟩ := h Empty
  exact enough M N e k

theorem sizes (h : M.Agrees N) (A : Type) [Fintype A] [DecidableEq A] :
    Module.finrank ℂ (M.Q A)=Module.finrank ℂ (N.Q A) :=
  (exchange M N h A).finrank_eq

theorem opposite [Fintype A] [DecidableEq A] (x : Spaces.on M.labels A) (y : Spaces.on N.labels A)
    (h : M.Agrees N) :
    M.exchange N h A (view M.labels x)=view N.labels y ↔
    ∀ G : Pattern r A, test x.val (M.read G)=test y.val (N.read G) := by
  rw [← (N.identify A).injective.eq_iff,Subtype.ext_iff,M.exchange_apply]
  exact funext_iff

end Holant.Framework.Observed.Model
