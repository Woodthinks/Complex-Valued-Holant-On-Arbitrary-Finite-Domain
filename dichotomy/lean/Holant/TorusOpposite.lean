import Holant.TorusFrame
import Holant.TorusMirror
import Holant.CartanOpposite

/-! Edgewise choice of simultaneous diagonalizations, including loops. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Torus
open Matrix Channel Change Conditional Holant.Cartan Holant.Cartan.Network
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {V J : Type} {I : V → Type}
    [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
    {K : (Σ v, I v) → Type} [∀ p, Fintype (K p)] [∀ p, Nonempty (K p)]
    [∀ p, DecidableEq (K p)]
    {R : ∀ p, Set (Op (K p))} {g : LocalKet I K}
    {s : J ⊕ J ≃ (Σ v, I v)}
    {e : ∀ j, K (src s j) ≃ K (dst s j)}

namespace System
open Gauge Mixing
variable {L : System R g s e} (T : L.Choices)

def Diagonal (Q : ∀ p, Rot (K p)) : Prop :=
  (∀ v, (localChoice T v).Frames (fun i => Q ⟨v,i⟩)) ∧
  ∀ j, Q (dst s j) = dualFrame (e j) (Q (src s j))

theorem diagonal_exists : ∃ Q, Diagonal T Q := by
  choose U hu using fun j =>
    (localChoice T (src s j).1).reads_exists (src s j).2
  let Q₀ : ∀ k, Rot (K (s k)) := fun k => match k with
    | .inl j => U j
    | .inr j => dualFrame (e j) (U j)
  let Q := Equiv.piCongrLeft (fun p => ↥(Rot (K p))) s Q₀
  have hq (k) : Q (s k) = Q₀ k :=
    congrFun ((Equiv.piCongrLeft (fun p => ↥(Rot (K p))) s).symm_apply_apply Q₀) k
  have h₁ (j) : Q (src s j) = U j := hq (.inl j)
  have h₂ (j) : Q (dst s j) = dualFrame (e j) (U j) := hq (.inr j)
  refine ⟨Q,?_,fun j => by rw [h₁,h₂]⟩
  have aux (p : Σ v, I v) (M : Op (K p)) (hm : M ∈ torus T p) :
      ∃ a, realRotate (Q p) a = M := by
    obtain ⟨k,rfl⟩ := s.surjective p
    cases k with
    | inl j =>
      change ∃ a, realRotate (Q (src s j)) a = M
      rw [h₁]
      exact hu j M hm
    | inr j =>
      let N := mirror (e j).symm M
      have he : mirror (e j) N = M := mirror_back (e j).symm M
      have hn := (opposite T j N).mp (he.symm ▸ hm)
      obtain ⟨a,ha⟩ := hu j N hn
      change ∃ b, realRotate (Q (dst s j)) b = M
      rw [h₂]
      exact ⟨a ∘ (e j).symm,by rw [← mirror_real,ha,he]⟩
  exact fun v i => aux ⟨v,i⟩

variable {T}
theorem Diagonal.transfer {Q : ∀ p, Rot (K p)} (H : Diagonal T Q) (j : J)
    (x : K (src s j) → ℝ) :
    (x ∘ (e j).symm) ∈ toral (R (dst s j)) (Q (dst s j)) ↔
      x ∈ toral (R (src s j)) (Q (src s j)) := by
  have hp (p) (z : K p → ℝ) : realRotate (Q p) z ∈ torus T p ↔ z ∈ toral (R p) (Q p) :=
    (H.1 p.1 p.2).iff z
  rw [← hp,← hp,H.2,← mirror_real,opposite]

end System
end Holant.Pauli.Torus
