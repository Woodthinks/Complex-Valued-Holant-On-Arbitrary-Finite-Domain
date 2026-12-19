import Holant.ClassicalTensorTerminal
import Holant.ClassicalBranchTest

/-!
# Prime or one-dimensional parent blocks

For these dimensions a common factor is either scalar or exhaustive.
Consequently all normalized nonzero branches are ready for the
rank-change lemma, even when neighboring blocks have different sizes.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker

namespace Center

open Conditional MatchedSpace Change Assembly

variable {X Y Z L : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype L]
  [DecidableEq Z]

def Indivisible (n : ℕ) : Prop := n = 1 ∨ Nat.Prime n

theorem indivisible {m n : ℕ} (h : Indivisible (m * n)) : m = 1 ∨ n = 1 := by
  rcases h with h|h
  · exact Or.inl (Nat.eq_one_of_dvd_one ⟨n,h.symm⟩)
  exact (Nat.prime_mul_iff.mp h).elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)

theorem sizes (M : Blocks X Y) (j : Fin M.n) {U : Matrix X Z ℂ}
    (hU : Uᴴ * U = 1) (h : U * Uᴴ = block M j) :
    Fintype.card Z = M.a j * M.b j := by
  have he := Matrix.trace_mul_comm Uᴴ U
  rw [hU,h,← chart_proj,Matrix.trace_mul_comm,chart_iso,Matrix.trace_one,Matrix.trace_one,
    Nat.cast_inj,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at he
  exact he

theorem small (M : Blocks X Y) (j : Fin M.n) {U : Matrix X Z ℂ}
    (hU : Uᴴ * U = 1) (h : U * Uᴴ = block M j)
    (R : Op (Z × L)) (hm : Matched R)
    (hs : slices R = (sector M j).map (liftOp Uᴴ))
    (hd : Indivisible (Fintype.card Z)) : Terminal R := by
  rw [sizes M j hU h] at hd
  rw [pulled_range] at hs
  obtain ⟨hv,hw⟩ := change_iso M j hU h
  rcases indivisible hd with ha|hb
  · apply scalar_case M j R hm _ hv hs
    exact Fintype.card_le_one_iff_subsingleton.mp (by simpa [Blocks.A] using ha.le)
  apply full_case M j R hm _ hw hs
  exact Fintype.card_le_one_iff_subsingleton.mp (by simpa [Blocks.B] using hb.le)

variable {I : Type} [Fintype I] [DecidableEq I] {B J K : I → Type}
  [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Nonempty (K i)]
  [∀ i, DecidableEq (B i)] [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (J i)]
  {E : ∀ i, J i → Op (B i)} {f : Config B → ℂ}
  {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} {P : ∀ i, Placement C D (B i)}
  {W : ∀ i, Op (B i)}

theorem ready (H : Physical S) (hf : Available P S f)
    (h : ∀ i, Finest S (P i) (W i) (E i))
    (hs : ∀ i, SupportOf (reduced f (Change.Bundle.one B i)) (W i))
    (hne : ∀ i, W i ≠ 0) (a : Config J) (U : ∀ i, Matrix (B i) (K i) ℂ)
    (hi : ∀ i, (U i)ᴴ * U i = 1) (hp : ∀ i, U i * (U i)ᴴ = E i (a i))
    (hn : NormOne ((kron U)ᴴ *ᵥ f)) (hd : ∀ i, Indivisible (Fintype.card (K i))) :
    Ready ((kron U)ᴴ *ᵥ f) := by
  have hz : (kron U)ᴴ *ᵥ f ≠ 0 := by
    intro he
    simp [he,NormOne] at hn
  refine ⟨hn,branch_rank H hf h hs a U hi hp hz,?_⟩
  intro t s ht Y _ A
  classical
  obtain ⟨T⟩ := simultaneous H hf h hs (hne t) ht
  have hu : U t * (U t)ᴴ = block T.M (T.e.symm (a t)) := by
    rw [← T.parent,Equiv.apply_symm_apply,hp]
  exact small T.M _ (hi t) hu _ (branch_test H hf h ht a U hi hp hn A)
    (T.intrinsic a U hi hp hz A) (hd t)

end Center

end Holant.Pauli

