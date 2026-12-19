import Holant.ScalarEmpiricalBooks
import Holant.ChannelFlagPairedForms
import Holant.ClassicalWitnessedPair

/-! One finite menu covers all paired passages in the chosen empirical
frames, including witnessed slots outside the least registered set. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace Holant.Many.Restart.EmpiricalScan
open Matrix Pauli Cook.Directed Channel Channel.Filtration
open Channel.Filtration.Physical (Input)
open Pauli.Sites.Selection
open scoped Classical

def pairForms (M K : FiniteForm.Menu) (d : ℕ) : FiniteForm.Menu where
  values := M.values ∪ (FiniteForm.registered K d 2).values
  finite := M.finite.union (FiniteForm.registered K d 2).finite
  algebraic := fun x hx => hx.elim (M.algebraic x) ((FiniteForm.registered K d 2).algebraic x)

variable (D : Type) [Fintype D] [DecidableEq D] [Nonempty D]

theorem uniform_book_frames :
    ∃ (K J : FiniteForm.Menu) (n : ℕ), 0 < n ∧
      ∀ {C W k : Type} [Field k] [Fintype C] [DecidableEq C] [Fintype W] [DecidableEq W]
        {I : W → Type} [∀ u,Fintype (I u)] [∀ u,DecidableEq (I u)]
        {v : Descent.Place k} {pin : (Σ u,I u) ≃ C × Bool} {X : Input v.A D I}
        {d : Data v pin X} {b : ℕ} (s : EmpiricalScan d b),
        ∃ (P : Placed s K) (t : s.PhaseTables),
          s.Selection.Period (s.r.updated s.adjusted t) n ∧
          Selected P.charts P.slots (s.r.updated s.adjusted t) J := by
  obtain ⟨e,he,hbound⟩ := Six.uniform_bound (Fintype.card D)
  let n := periodOrder D 1 e
  have hn : 0 < n := periodOrder_pos (D := D) 1 e
  obtain ⟨M,hM⟩ := FiniteForm.uniform_projective (Fintype.card D) n
  obtain ⟨K,hK⟩ := FiniteForm.enough (Fintype.card D)
  let J := pairForms M K (Fintype.card D)
  refine ⟨K,Placed.passageMenu J,n,hn,?_⟩
  intro C W k _ _ _ _ _ I _ _ v pin X d b s
  obtain ⟨t,P,ht,hForms⟩ := s.placed_pure_pair_forms Nat.one_pos he hbound hK
    (fun Y _ _ _ hY => hM Y n hY hn le_rfl)
  refine ⟨P,t,ht,P.selected_of_pairs (s.r.updated s.adjusted t) ?_⟩
  intro w a c H i j hj Q
  dsimp only
  intro _
  let x := s.Selection.point w a i
  have hxy := witnessed_pair_iff d.valid a (s.flat t).available hj
  by_cases hx : s.Selection.witnessed x
  · obtain ⟨z,hz,h⟩ := witnessed_pair_form P.charts P.slots d.valid P.marked a
      ((s.flat t).available w) H Q hx (hxy.mp hx)
    exact ⟨z,hz,fun u v => Or.inr (h u v)⟩
  · obtain ⟨z,hz,h⟩ := hForms w a c H i j hj Q hx (mt hxy.mpr hx)
    exact ⟨z,hz,fun u v => Or.inl (h u v)⟩

end Holant.Many.Restart.EmpiricalScan
