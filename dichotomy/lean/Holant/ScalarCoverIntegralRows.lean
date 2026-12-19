import Holant.ScalarCoverFibreData
import Holant.ScalarBookRetained
import Holant.ScalarCoverSplitData

/-! Choose the integral registered rows and pure pair tables of a fixed
compatible cover occupation. Every nonzero entry remains nonzero after
reduction, so the extracted numerical fibre has live anchors. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Matrix Channel Cook.Directed Change Slot.Array Many.Local
open Channel.Filtration.Physical (Input)
open Holant.Pauli.Torus
open scoped Classical

structure IntegralRowsCore {k : Type} [Field k] (ν : Descent.Place k)
    {V J : Type} (R : V → Type) (A B : J → Type) where
  reg : ∀ v, R v → ν.A
  dual : ∀ v, R v → ν.A
  pure : ∀ j, Matrix (A j) (B j) ν.A
  dual_eq : ∀ v a, ν.A.subtype (dual v a) = star (ν.A.subtype (reg v a))
  reg_live : ∀ v a, ν.A.subtype (reg v a) ≠ 0 → ν.reduce (reg v a) ≠ 0
  dual_live : ∀ v a, ν.A.subtype (dual v a) ≠ 0 → ν.reduce (dual v a) ≠ 0
  pure_live : ∀ j i l, ν.A.subtype (pure j i l) ≠ 0 → ν.reduce (pure j i l) ≠ 0

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D] [DecidableEq D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection}
  {A : W.Diagonal r} {F : W.Slots}
  {Ω : Type} {f : Input ℂ D I}
  (x : Ω → ∀ v, Occupied W f v) (T : ∀ u, CoverBlock (A:=A) (F:=F) x u)
  {k : Type} [Field k] (ν : Descent.Place k) {L : Set ℂ} (book : ∀ v, Book F f L v)

abbrev RetainedRow (u : Ω × V) :=
  Slice (W.Row u.2 (x u.1 u.2).val) (retained x u)

abbrev CoverIntegralData :=
  IntegralRowsCore ν (RetainedRow x)
    (fun p : CoverPair x T => W.Row p.1.2 (x p.1.1 p.1.2).val p.2.val.val.1)
    (fun p : CoverPair x T => W.Row p.1.2 (x p.1.1 p.1.2).val p.2.val.val.2)

abbrev IntegralRows (ν : Descent.Place k) (book : ∀ v, Book F f L v)
    (x : Ω → ∀ v, Occupied W f v) (T : ∀ u, CoverBlock (A:=A) (F:=F) x u) :=
  {rows : CoverIntegralData x T ν //
    (∀ u, ∃ c : ℂ, c ≠ 0 ∧ ν.A.subtype ∘ rows.reg u = c • Book.residualRow (x u.1 u.2) (T u)) ∧
      RowSeparation x T book (fun u a => ν.A.subtype (rows.reg u a)) (fun p => (rows.pure p).map ν.A.subtype)}

namespace IntegralRows
variable {x T ν book}

abbrev reg (rows : IntegralRows ν book x T) := rows.val.reg
abbrev dual (rows : IntegralRows ν book x T) := rows.val.dual
abbrev pure (rows : IntegralRows ν book x T) := rows.val.pure
abbrev dual_eq (rows : IntegralRows ν book x T) := rows.val.dual_eq
abbrev reg_live (rows : IntegralRows ν book x T) := rows.val.reg_live
abbrev dual_live (rows : IntegralRows ν book x T) := rows.val.dual_live
abbrev pure_live (rows : IntegralRows ν book x T) := rows.val.pure_live
abbrev reg_source (rows : IntegralRows ν book x T) := rows.property.1
abbrev product (rows : IntegralRows ν book x T) := rows.property.2

end IntegralRows

end Holant.Pauli.Sites.Selection.Plan.Viewed
