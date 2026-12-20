import Holant.ClassicalUniformPrefixLive
import Holant.ClassicalUniformCenterScalarFold
import Holant.MachineFuseLift

/-! Choose a dependent family of bases only on complete and occupied
branches. The trichotomy also keeps the exact zero and scalar branches. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Slot.Hilbert
open Matrix Channel UniformCenter
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {X A B : Type} [Fintype X] [DecidableEq X]
  [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B]
  (U : Matrix X (A × B) ℂ) (live full : Prop) (M : Op ((X × X) × (X × X)))

def CenterAt : Prop :=
  (¬live → M = 0) ∧ (live → ¬full → M = scalarSlotCenter U) ∧
  (live → full → ∃ n : ℕ, ∃ _ : AddCommGroup (Fin n), ∃ T : Projective A (Fin n),
    M = ∑ t,Channel.outer (packetLine U T t))

structure CenterChoice where
  n : ℕ
  [group : AddCommGroup (Fin n)]
  basis : decide live = true → decide full = true → Projective A (Fin n)
  shape : M = liveCenter U (Fintype.card (A × A) : ℂ)⁻¹
    (decide live) (decide full) basis

attribute [instance] CenterChoice.group

omit [Fintype X] [DecidableEq X] in
theorem choose_center (h : CenterAt U live full M) :
    Nonempty (CenterChoice U live full M) := by
  by_cases l : live
  · by_cases f : full
    · obtain ⟨n,g,T,s⟩ := h.2.2 l f
      let _ := g
      refine ⟨⟨n,fun _ _ => T,?_⟩⟩
      have aux (a b : Bool) (u : a = true) (v : b = true) :
          M = liveCenter U (Fintype.card (A × A) : ℂ)⁻¹ a b (fun _ _ => T) := by
        subst a b
        exact s
      exact aux _ _ (decide_eq_true l) (decide_eq_true f)
    · refine ⟨⟨1,fun _ e => (f (of_decide_eq_true e)).elim,?_⟩⟩
      have aux (a b : Bool) (R : a = true → b = true → Projective A (Fin 1))
          (u : a = true) (v : b = false) :
          M = liveCenter U (Fintype.card (A × A) : ℂ)⁻¹ a b R := by
        subst a b
        exact h.2.1 l f
      exact aux _ _ _ (decide_eq_true l) (decide_eq_false f)
  · refine ⟨⟨1,fun e _ => (l (of_decide_eq_true e)).elim,?_⟩⟩
    have aux (a b : Bool) (R : a = true → b = true → Projective A (Fin 1))
        (u : a = false) :
        M = liveCenter U (Fintype.card (A × A) : ℂ)⁻¹ a b R := by
      subst a
      exact h.1 l
    exact aux _ _ _ (decide_eq_false l)

omit [Fintype X] [DecidableEq X] in
theorem CenterChoice.full_value (r : CenterChoice U live full M)
    (l : live) (f : full) :
    M = ∑ i,Channel.outer (packetLine U (r.basis (decide_eq_true l) (decide_eq_true f)) i) := by
  have aux (a b : Bool) (T : a = true → b = true → Projective A (Fin r.n))
      (ha : a = true) (hb : b = true) :
      liveCenter U (Fintype.card (A × A) : ℂ)⁻¹ a b T =
        ∑ i,Channel.outer (packetLine U (T ha hb) i) := by
    subst a b
    rfl
  exact r.shape.trans (aux _ _ r.basis (decide_eq_true l) (decide_eq_true f))

end Holant.Pauli.Slot.Hilbert
