import Holant.SharedMarginal
import Holant.ClassicalIncluded

/-! The algebra of operators implemented in occupied coordinates. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Assembly
open Matrix Channel Cook.Directed Change
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {C D I X Y : Type} [Fintype I] [DecidableEq I]
  {B K : I → Type} [∀ i, Fintype (B i)] [∀ i, Fintype (K i)]
  [∀ i, Nonempty (B i)] [∀ i, Nonempty (K i)] [∀ i, DecidableEq (K i)]
  [Fintype C] [DecidableEq C] [Fintype D] {base : Cook.Directed.Bundle C}
  {s : Finset I} {j : I} {P : ∀ i, Placement C D (B i)}
  {S : Set (Gate base D)} {U : ∀ i, Matrix (B i) (K i) ℂ} {g : Config K → ℂ}

def returns [Fintype Y] (P : Placement C D X) (S : Set (Gate base D))
    (U : Matrix X Y ℂ) : Set (Op Y) := {M | P.Allows S (Channel.expand U M)}

namespace returns
variable [Fintype X] [Fintype Y] [DecidableEq Y] {Q : Placement C D X}
    {A : Matrix X Y ℂ} {M N : Op Y}

omit [Fintype X] in
theorem one (hu : Q.Allows S (A * Aᴴ)) : 1 ∈ returns Q S A := by
  change Q.Allows S (Channel.expand A 1)
  rwa [Channel.expand,Matrix.mul_one]

theorem mul (hi : Aᴴ * A = 1) (h : M ∈ returns Q S A) (k : N ∈ returns Q S A) :
    M * N ∈ returns Q S A := by
  change Q.Allows S (Channel.expand A (M * N))
  rw [← expand_mul hi]
  exact Placement.Allows.mul h k

omit [Fintype X] [DecidableEq Y] in
theorem star (H : Physical S) (h : M ∈ returns Q S A) :
    Mᴴ ∈ returns Q S A := by
  change Q.Allows S (Channel.expand A Mᴴ)
  rw [← expand_star]
  exact Placement.Allows.adjoint h H.adjoint

variable [DecidableEq D] [Nonempty D] [DecidableEq X]
theorem power (H : Physical S) (hi : Aᴴ * A = 1)
    (h : M ∈ returns Q S A) (hp : M.PosSemidef) (t : ℝ) :
    powerAt hp t ∈ returns Q S A := by
  change Q.Allows S (Channel.expand A (powerAt hp t))
  rw [← powerAt_expand (expand_pos A hp) hp hi rfl]
  exact H.supported_power _ h t

end returns

theorem Included.conditional [DecidableEq D] [Nonempty D] [Fintype Y] [DecidableEq Y]
    (h : Included P S U g) (H : Physical S)
    (M : Change.Bundle K s Y) (hj : j ∉ s) :
    let R := reduced g (M.add j hj)
    left (((1 : Op (K j)) ⊗ₖ right R) * powerAt (reduced_psd g (M.add j hj)) 0) ∈
      returns (P j) S (U j) := by
  obtain ⟨A,ha⟩ := Along.ordered U h.iso M
  let L : Layout P ((Change.Bundle.view B s).add j hj) ((P j).pair (space P s)) :=
    (single P j).pair (view P s) (by simpa using hj) (by simp)
  have q : Along U ((Change.Bundle.view B s).add j hj) (M.add j hj) (U j ⊗ₖ A) :=
    (Along.single U h.iso j).pair ha (by simpa using hj) (by simp)
  let R := reduced g (M.add j hj)
  have hr : R ∈ returns ((P j).pair (space P s)) S (U j ⊗ₖ A) := h.marginal L q
  have hm : right R ∈ returns (space P s) S A := by
    have he : right R = reduced g M :=
      reduced_right g (Change.Bundle.one K j) M (by simpa using hj) (by simp)
    rw [he]
    exact h.marginal (view P s) ha
  have hu : ((1 : Op (K j)) ⊗ₖ right R) ∈ returns ((P j).pair (space P s)) S (U j ⊗ₖ A) := by
    change Placement.Allows _ _ (Channel.expand _ _)
    rw [expand_pair]
    exact Placement.Allows.pair (returns.one (h.gate j)) hm
  have ht := returns.mul q.iso hu (returns.power H q.iso hr (reduced_psd g _) 0)
  change (P j).Allows S (Channel.expand _ _)
  rw [← left_expand _ ha.iso]
  exact Placement.Allows.left ht

end Holant.Pauli.Assembly
