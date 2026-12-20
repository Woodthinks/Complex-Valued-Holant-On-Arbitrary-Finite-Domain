import Holant.ScalarCoverIntegralRows
import Holant.ScalarBookPurePalette


/-! Lifting a family of protected coefficients into the local ring. -/
set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Matrix Channel Cook.Directed Change Slot.Array Many.Local
open Channel.Filtration.Physical (Input)
open Holant.Pauli.Torus PhaseFlow.Palette Oracle.Tour
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D] [DecidableEq D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection}
  {A : W.Diagonal r} {F : W.Slots}
  {Ω : Type} {f : Input ℂ D I}
  (x : Ω → ∀ v, Occupied W f v) (T : ∀ u, CoverBlock (A:=A) (F:=F) x u)
  {k : Type} [Field k] (ν : Descent.Place k) {L : Set ℂ} (book : ∀ v, Book F f L v)

private def integralEntry (z : ℂ) (unit : z ≠ 0 → ν.A.valuation z = 1) : ν.A :=
  ⟨z,(ν.A.valuation_le_one_iff z).mp (by
    by_cases hz : z = 0
    · simp [hz]
    · exact (unit hz).le)⟩

theorem chosenIntegralData {U J : Type} {R : U → Type} {L H : J → Type}
    (a : ∀ u, R u → ℂ) (m : ∀ j, Matrix (L j) (H j) ℂ)
    (live : ∀ u z, a u z ≠ 0 → ν.A.valuation (a u z) = 1 ∧ ν.A.valuation (star (a u z)) = 1)
    (pairLive : ∀ j i l, m j i l ≠ 0 → ν.A.valuation (m j i l) = 1) :
    ∃ data : IntegralRowsCore ν R L H, (∀ u,ν.A.subtype ∘ data.reg u = a u) ∧
      (∀ j,(data.pure j).map ν.A.subtype = m j) :=
  ⟨⟨fun u z => integralEntry ν (a u z) (fun nz => (live u z nz).1),
    fun u z => integralEntry ν (star (a u z)) (fun nz => (live u z (star_ne_zero.mp nz)).2),
    fun j i l => integralEntry ν (m j i l) (pairLive j i l),
    fun _ _ => rfl,
    fun u z nz => (ν.unit_iff _).mpr (live u z nz).1,
    fun u z nz => (ν.unit_iff _).mpr (live u z (star_ne_zero.mp nz)).2,
    fun j i l nz => (ν.unit_iff _).mpr (pairLive j i l nz)⟩,fun _ => rfl,fun _ => rfl⟩

end Holant.Pauli.Sites.Selection.Plan.Viewed
