import Holant.ChannelFlagRegisteredLineMenu
import Holant.MachineWeylPalette

/-! Choose a common algebraic Weyl palette for the actual registered
row frames of a physical placement. The selection applies before the
cover, its retained head positions, or their labels are prescribed. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section

namespace Holant.Many.Restart.EmpiricalScan

open Matrix Pauli Cook.Directed Channel Gauge Channel.Filtration
open Channel.Filtration.Physical (Input)
open Pauli.Sites.Selection Oracle.Chart.Weyl
open scoped Classical

variable {C D W k : Type} [Field k] [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype W] [DecidableEq W]
  {I : W → Type} [∀ u,Fintype (I u)] [∀ u,DecidableEq (I u)]
  {v : Descent.Place k} {pin : (Σ u,I u) ≃ C × Bool} {X : Input v.A D I}
  {d : Data v pin X} {b : ℕ} {s : EmpiricalScan d b}

theorem uniform_registered_chart_palette (D : Type) [Fintype D] [DecidableEq D] [Nonempty D]
    (M : FiniteForm.Menu) :
    ∃ L : FiniteForm.Menu,
      ∀ {C W k : Type} [Field k] [Fintype C] [DecidableEq C] [Fintype W] [DecidableEq W]
      {I : W → Type} [∀ u,Fintype (I u)] [∀ u,DecidableEq (I u)]
      {v : Descent.Place k} {pin : (Σ u,I u) ≃ C × Bool} {X : Input v.A D I}
      {d : Data v pin X} {b : ℕ} {s : EmpiricalScan d b} (P : s.Placed M),
      ∃ A : ∀ x (hx : s.Selection.witnessed x), AlgebraicChart (Fintype.card D) (P.rowRegister x hx),
        ∀ x hx i, pack (A x hx).U (A x hx).V (A x hx).P.val i ∈ L.values := by
  obtain ⟨L,hL⟩ := chart_palette (Projective.projectorMenu M (Fintype.card D)) (Fintype.card D)
  refine ⟨L,?_⟩
  intro C W k _ _ _ _ _ I _ _ v pin X d b s P
  have h (x : s.Selection.Point) (hx : s.Selection.witnessed x) :
      ∃ A : AlgebraicChart (Fintype.card D) (P.rowRegister x hx), ∀ i, pack A.U A.V A.P.val i ∈ L.values := by
    have hdim := (s.Selection.item x.1).L.slot_le x.2.1 x.2.2
    have hcount : Fintype.card (Fin (P.packet x hx).n) ≤ Fintype.card D ^ 2 := by
      rw [Fintype.card_fin,(P.packet x hx).size]
      exact Nat.pow_le_pow_left hdim 2
    exact hL (SpaceAt x) (Fin (P.packet x hx).n) (P.rowRegister x hx) hdim hcount
      (P.rowRegister_entry x hx) (P.rowRegister_applicable x hx)
  choose A hA using h
  exact ⟨A,hA⟩

def RegisteredChartMenu (D : Type) [Fintype D] [DecidableEq D] [Nonempty D]
    (M L : FiniteForm.Menu) : Prop :=
  ∀ {C W k : Type} [Field k] [Fintype C] [DecidableEq C] [Fintype W] [DecidableEq W]
    {I : W → Type} [∀ u,Fintype (I u)] [∀ u,DecidableEq (I u)]
    {v : Descent.Place k} {pin : (Σ u,I u) ≃ C × Bool} {X : Input v.A D I}
    {d : Data v pin X} {b : ℕ} {s : EmpiricalScan d b} (P : s.Placed M),
    ∃ A : ∀ x (hx : s.Selection.witnessed x), AlgebraicChart (Fintype.card D) (P.rowRegister x hx),
      ∀ x hx i,pack (A x hx).U (A x hx).V (A x hx).P.val i ∈ L.values

noncomputable def canonicalRegisteredChartMenu (D : Type) [Fintype D] [DecidableEq D] [Nonempty D]
    (M : FiniteForm.Menu) : FiniteForm.Menu :=
  (uniform_registered_chart_palette D M).choose

theorem canonicalRegisteredChartMenu_spec (D : Type) [Fintype D] [DecidableEq D] [Nonempty D]
    (M : FiniteForm.Menu) : RegisteredChartMenu D M (canonicalRegisteredChartMenu D M) :=
  (uniform_registered_chart_palette D M).choose_spec

theorem registered_chart_palette (M : FiniteForm.Menu) :
    ∃ L : FiniteForm.Menu, ∀ P : s.Placed M,
      ∃ A : ∀ x (hx : s.Selection.witnessed x), AlgebraicChart (Fintype.card D) (P.rowRegister x hx),
        ∀ x hx i, pack (A x hx).U (A x hx).V (A x hx).P.val i ∈ L.values := by
  obtain ⟨L,hL⟩ := uniform_registered_chart_palette D M
  exact ⟨L,fun P => hL P⟩

end Holant.Many.Restart.EmpiricalScan
