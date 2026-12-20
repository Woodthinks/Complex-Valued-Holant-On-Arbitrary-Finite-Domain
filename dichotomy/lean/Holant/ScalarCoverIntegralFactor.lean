import Holant.ScalarCoverIntegralRows

/-! The pointwise form of the integral row factorization. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 260000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan.Viewed.IntegralRows
open Matrix Channel Cook.Directed Change Slot.Array Many.Local
open Holant.Pauli.Torus
open Channel.Filtration.Physical (Input)
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D] [DecidableEq D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection}
  {A : W.Diagonal r} {F : W.Slots}
  {Ω : Type} {f : Input ℂ D I}
  (x : Ω → ∀ v, Occupied W f v) (T : ∀ u, CoverBlock (A:=A) (F:=F) x u)
  {k : Type} [Field k] (ν : Descent.Place k) {L : Set ℂ} (book : ∀ v, Book F f L v)

variable {x T ν book}

/-- Reading the pure product in the original pair coordinates preserves
the integral lifts selected in the local register. -/
abbrev factor_at (rows : IntegralRows ν book x T) (u : Ω × V)
    (z : Config (W.Row u.2 (x u.1 u.2).val)) :=
  (rows.property.2 u z).trans
    (congrArg (fun c => ν.A.subtype (rows.val.reg u (fun i => z i.val)) * c)
      (pureLocalTerm.eq_def x T (fun p => (rows.val.pure p).map ν.A.subtype) u z))

end Holant.Pauli.Sites.Selection.Plan.Viewed.IntegralRows
