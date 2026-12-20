import Holant.ScalarCoverIntegralFactor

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

private theorem point_map {J E : Type} [Fintype J]
    {A B : J → Type} (φ : E → ℂ) (P : ∀ i,Matrix (A i) (B i) E)
    (a : ∀ i,A i) (b : ∀ i,B i) {u v : ℂ}
    (h : u = v * ∏ i, (P i).map φ (a i) (b i)) :
    u = v * ∏ i,φ (P i (a i) (b i)) := h

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D] [DecidableEq D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection}
  {A : W.Diagonal r} {F : W.Slots}
  {Ω : Type} {f : Input ℂ D I}
  (x : Ω → ∀ v, Occupied W f v) (T : ∀ u, CoverBlock (A:=A) (F:=F) x u)
  {k : Type} [Field k] (ν : Descent.Place k) {L : Set ℂ} (book : ∀ v, Book F f L v)

variable {x T ν book}

abbrev point_factor (rows : IntegralRows ν book x T) (u : Ω × V)
    (z : Config (W.Row u.2 (x u.1 u.2).val)) :=
  point_map (J:=(T u).ready.LeftOut (retained x u))
    (A:=fun j => W.Row u.2 (x u.1 u.2).val j.val.val.1)
    (B:=fun j => W.Row u.2 (x u.1 u.2).val j.val.val.2)
    ν.A.subtype (fun j => rows.val.pure ⟨u,j⟩)
    (fun j => z j.val.val.1) (fun j => z j.val.val.2)
    (rows.factor_at u z)

end Holant.Pauli.Sites.Selection.Plan.Viewed.IntegralRows
