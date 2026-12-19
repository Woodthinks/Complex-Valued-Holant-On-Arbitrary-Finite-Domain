import Holant.ClassicalInput

/-!
# The refinement alternative for a pure array

For each position, one can restrict a proper support, expose a sector
equality, split a proper matrix factor, or reach terminal cuts. All cut
tests are obtained from a single copy of the available doubled array.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder

namespace Assembly

open MatchedSpace Change

variable {C D X I : Type} [Fintype I] [DecidableEq I]
  {B : I → Type} [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)]
  {s : Finset I} {j : I} (P : ∀ i, Placement C D (B i))

def place (M : Change.Bundle B s X) : Placement C D X where
  bundle := ports P s
  sign c p := (P p.1).sign c p.2
  basis := (coordinate P s).trans ((Change.Bundle.view B s).equiv M)

def layout (M : Change.Bundle B s X) : Layout P M (place P M) where
  slots _ := Equiv.refl _
  read x y a ha := by
    rw [← (Change.Bundle.view B s).equiv_read M a]
    exact congrArg ((Change.Bundle.view B s).equiv M) (funext fun i => ha _ i.property)

variable {P} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  {A : Cook.Directed.Bundle C} {S : Set (Gate A D)} {f : Config B → ℂ}

theorem Available.cut [Fintype X] (hf : Available P S f) (H : Physical S) (hn : NormOne f)
    (M : Change.Bundle B s X) (hj : j ∉ s) :
    ∃ N : Blocks (B j) X, N.rho = reduced f (M.add j hj) ∧
      ((P j).pair (P j)).Allows S (Register.control (block N) (block N)) := by
  classical
  let L : Layout P (M.add j hj) ((P j).pair (place P M)) :=
    (single P j).pair (layout P M) (by simpa using hj) (by simp)
  have hg := L.marginal hf
  have ht := reduced_trace f (M.add j hj) hn
  have hl : reduced f (M.add j hj) ≠ 0 := by
    intro he
    rw [he,Matrix.trace_zero] at ht
    exact zero_ne_one ht
  obtain ⟨c,_,N,he⟩ := H.positive _ _ hg (reduced_psd f _) hl
  have hc := congrArg trace he
  rw [N.rho_trace,Matrix.trace_smul,ht,smul_eq_mul,mul_one] at hc
  rw [← hc,one_smul] at he
  exact controlled H.adjoint hg ⟨N,he⟩

omit [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] in
theorem faithful [Fintype X] {R : Op X} (h : R.PosSemidef)
    (hr : R.rank = Fintype.card X) : R.PosDef := by
  classical
  apply h.posDef_iff_isUnit.mpr
  apply Matrix.mulVec_surjective_iff_isUnit.mp
  apply (LinearMap.range_eq_top (f := R.mulVecLin)).mp
  apply Submodule.eq_top_of_finrank_eq
  rw [Module.finrank_fintype_fun_eq_card]
  exact hr

def Proper {Y : Type} [Fintype X] [Fintype Y] (N : Blocks X Y) :=
  Nontrivial (Fin N.n) ∨ ∃ i, Nontrivial (N.A i) ∧ Nontrivial (N.B i)

structure Refinement (P : ∀ i, Placement C D (B i)) (S : Set (Gate A D))
    (f : Config B → ℂ) where
  j : I
  s : Finset I
  outside : j ∉ s
  Y : Type
  [finite : Fintype Y]
  rest : Change.Bundle B s Y
  N : Blocks (B j) Y
  source : N.rho = reduced f (rest.add j outside)
  register : ((P j).pair (P j)).Allows S (Register.control (block N) (block N))
  full : (left N.rho).PosDef
  proper : Proper N

attribute [instance] Refinement.finite

theorem Available.alternative (hf : Available P S f) (H : Physical S) (hn : NormOne f) :
    (∃ j, (reduced f (Change.Bundle.one B j)).rank < Fintype.card (B j)) ∨
      Nonempty (Refinement P S f) ∨ Ready f := by
  classical
  by_cases hr : ∃ j, (reduced f (Change.Bundle.one B j)).rank < Fintype.card (B j)
  · exact Or.inl hr
  push Not at hr
  have hp (j : I) : (reduced f (Change.Bundle.one B j)).PosDef :=
    faithful (reduced_psd f _) (le_antisymm (Matrix.rank_le_card_width _) (hr j))
  refine Or.inr (or_iff_not_imp_left.mpr fun hh => ⟨hn,hp,?_⟩)
  intro j s hj Y hY M
  obtain ⟨N,he,hg⟩ := hf.cut H hn M hj
  have hl : (left N.rho).PosDef := by rw [he,first]; exact hp j
  have ht : ¬ Proper N := fun h => hh ⟨⟨j,s,hj,Y,M,N,he,hg,hl,h⟩⟩
  have hs : Subsingleton (Fin N.n) := not_nontrivial_iff_subsingleton.mp
    (fun h => ht (Or.inl h))
  obtain ⟨i⟩ := amplitude_nonempty N.p
  refine ⟨N,he,hs,i,?_⟩
  rcases subsingleton_or_nontrivial (N.A i) with ha|ha
  · exact Or.inl ha
  exact Or.inr (not_nontrivial_iff_subsingleton.mp (fun h => ht (.inr ⟨i,ha,h⟩)))

end Assembly

end Holant.Pauli

