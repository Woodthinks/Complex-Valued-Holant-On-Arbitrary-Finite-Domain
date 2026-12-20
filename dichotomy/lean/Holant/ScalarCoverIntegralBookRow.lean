import Holant.ScalarBookPurePalette

/-! One row of a normalized book, before indexing the copies in a
cover. The matrix dimensions are exactly those of the two pure ends. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan.Viewed.Book
open Matrix Channel Cook.Directed Change Finset
open Channel.Filtration.Physical (Input)
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection}
  {A : W.Diagonal r} {F : W.Slots} {f : Input ℂ D I} {L : Set ℂ} {v : V}
  (b : Book F f L v) (a : Occupied W f v) (T : Block (A:=A) (F:=F) (f:=f) v a.val)

open Slot.Toral Oracle.Tour PhaseFlow.Palette

variable {k : Type} [Field k] (ν : Descent.Place k)

def NormalizedPair (p : T.ready.LeftOut (W.retainedAt f v a.val))
    (U : Matrix (PairLeft a T p) (PairRight a T p) ℂ) : Prop :=
  (∃ c : ℂ,c ≠ 0 ∧ U = c • pureRow a T p) ∧ enumeratedDet U (pair_card a T p) = 1

set_option genSizeOf false in
set_option genInjectivity false in
structure ChosenRow where
  ket : Slice (W.Row v a.val) (W.retainedAt f v a.val) → ℂ
  pair : ∀ p : T.ready.LeftOut (W.retainedAt f v a.val), Matrix (PairLeft a T p) (PairRight a T p) ℂ
  normalized : ∀ p, NormalizedPair a T p (pair p)
  listed : ∀ p i j, pair p i j ∈ detNormalized L (Fintype.card D)
  shape : ∃ c : ℂ,c ≠ 0 ∧ ket = c • residualRow a T
  live : ∀ z, ket z ≠ 0 → ν.A.valuation (ket z) = 1 ∧ ν.A.valuation (star (ket z)) = 1
  factor : ∀ y, b.g a y = ket (fun i => y i.val) * ∏ p, pair p (y p.val.val.1) (y p.val.val.2)

theorem chosenRow_exists (hν : ν.Avoids (protect L))
    (hM : ν.Avoids (protect (detNormalized L (Fintype.card D)))) :
    Nonempty (ChosenRow b a T ν) := by
  refine Exists.elim (b.normalized_row a T ν hν hM) fun ket h => ?_
  refine Exists.elim h fun pair e => ?_
  exact ⟨⟨ket,pair,e.1,e.2.1,e.2.2.1,e.2.2.2.1,e.2.2.2.2⟩⟩

end Holant.Pauli.Sites.Selection.Plan.Viewed.Book
