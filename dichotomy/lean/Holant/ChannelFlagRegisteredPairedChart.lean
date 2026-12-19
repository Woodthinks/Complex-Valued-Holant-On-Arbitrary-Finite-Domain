import Holant.ChannelFlagRegisteredOpposite
import Holant.MachineWeylFrameHEq
import Holant.MachineWeylRename
import Holant.MachineWeylSpecialization
import Holant.ClassicalRouteFramedReverse

/-! A witnessed head slot needs only one Weyl chart. The actual opposite
slot uses its inverse transpose, with the index identification supplied
by the physical wire. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace Holant.Many.Restart.EmpiricalScan.Placed

open Matrix Pauli Cook.Directed Channel Gauge Channel.Filtration Quadratic
open Channel.Filtration.Physical (Input)
open Pauli.Sites.Selection Oracle.Chart.Weyl
open scoped Classical

variable {C D W k : Type} [Field k] [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype W] [DecidableEq W]
  {I : W → Type} [∀ u,Fintype (I u)] [∀ u,DecidableEq (I u)]
  {v : Descent.Place k} {pin : (Σ u,I u) ≃ C × Bool} {X : Input v.A D I}
  {d : Data v pin X} {b : ℕ} {s : EmpiricalScan d b} {M : FiniteForm.Menu} (P : s.Placed M)
  {x y : s.Selection.Point} {H : Matrix (SpaceAt x) (SpaceAt y) ℂ}
  {G B : Type} [Fintype G] [DecidableEq G] [AddCommGroup G] [AddCommGroup B]
  {U : Matrix (SpaceAt x) G ℂ} {V : Matrix G (SpaceAt x) ℂ} {χ : Characters G B ℂ}

theorem rowRegister_paired_coordinates (g : s.Selection.Wire x y H) (hx : s.Selection.witnessed x)
    (h : Coordinates (P.rowRegister x hx) U V χ) :
    ∃ e : SpaceAt y ≃ SpaceAt x, (∀ j, HEq (e j) j) ∧
      Coordinates (P.rowRegister y (g.witnessed.mp hx)) (Vᵀ.submatrix e id) (Uᵀ.submatrix id e) χ := by
  obtain ⟨j,hj⟩ := g.peer_index (Classical.arbitrary (SpaceAt x))
  let e : SpaceAt y ≃ SpaceAt x := Equiv.cast (type_eq_of_heq hj).symm
  have he (u : SpaceAt y) : HEq (e u) u := cast_heq _ _
  refine ⟨e,he,?_⟩
  have hy := g.witnessed.mp hx
  have hq := P.rowRegister_along_wire g hx
  have hc := P.register_count_reindex e hy hx
  have hr := reframe_fin_register e he hc hq
  exact (h.opposite.reframe e).cover (fun i => by
    obtain ⟨j,eq⟩ := hr i
    exact ⟨j,eq.symm⟩)

end Holant.Many.Restart.EmpiricalScan.Placed
