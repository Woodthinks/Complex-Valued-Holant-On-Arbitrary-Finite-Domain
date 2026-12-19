import Holant.ScalarCoverSplit
import Holant.ScalarBookCharacter

/-! The two parts of an exact cover separation need unit tests only on
their nonzero values. -/

set_option autoImplicit false
set_option maxHeartbeats 180000
noncomputable section
namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Matrix Channel Cook.Directed Change Slot.Array Many.Local
open Channel.Filtration.Physical (Input)
open Holant.Pauli.Torus
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D] [DecidableEq D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection}
  {A : W.Diagonal r} {F : W.Slots} {pin : (Σ v, I v) ≃ C × Bool}
  {P : Plan pin A F} (B : P.Viewed)
  {Ω : Type} [Fintype Ω] [DecidableEq Ω] {f : Input ℂ D I}
  (edge : C → Equiv.Perm Ω) (x : Ω → ∀ v, Occupied W f v)
  (h : ∀ q e, (B.branchNetwork f).label e true
    (x (edge e q) ((B.branchNetwork f).site e true)) =
      (B.branchNetwork f).label e false (x q ((B.branchNetwork f).site e false)))
  (hal : Aligned N.sides pin) (T : ∀ u, CoverBlock (A:=A) (F:=F) x u)
  {k : Type} [Field k] (ν : Descent.Place k)

theorem cover_phaseFree_unit_of_separation {L : Set ℂ} (book : ∀ v, Book F f L v)
    (hU : ∀ e, B.U (pin.symm (e,true)) = (B.U (pin.symm (e,false)))ᴴᵀ)
    (s : KeptTable x) (M : ∀ p : CoverPair x T, PairTable x T p) (rows : RowSeparation x T book s M)
    (registered : let z := B.keptSum edge x h hal s
      z ≠ 0 → ν.A.valuation z = 1 ∧ ν.A.valuation (star z) = 1)
    (pureUnit : let z := B.pureSum edge x h hal T M
      z ≠ 0 → ν.A.valuation z = 1 ∧ ν.A.valuation (star z) = 1) :
    let z := trace (tensor (liftPin pin edge) (fun u => (book u.2).phaseFree (x u.1 u.2)))
    z ≠ 0 → ν.A.valuation z = 1 ∧ ν.A.valuation (star z) = 1 := by
  dsimp only
  rw [B.cover_phaseFree_split edge x h hal T book hU s M rows]
  intro hz
  obtain ⟨hr,hrs⟩ := registered (left_ne_zero_of_mul hz)
  obtain ⟨hp,hps⟩ := pureUnit (right_ne_zero_of_mul hz)
  simp only [star_mul',map_mul,hr,hrs,hp,hps,one_mul,and_self]

end Holant.Pauli.Sites.Selection.Plan.Viewed
