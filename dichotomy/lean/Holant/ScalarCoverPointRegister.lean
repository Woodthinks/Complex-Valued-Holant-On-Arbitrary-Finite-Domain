import Holant.ChannelFlagRegisteredCoverFit
import Holant.ScalarCoverSlotPacket
import Holant.MachineScanPlace

/-! Transport a whole numbered packet, with its reduction, from a
retained incidence to the corresponding marked head. -/

set_option autoImplicit false
set_option maxHeartbeats 280000
noncomputable section

namespace Holant.Oracle.Chart.Transfer
open Matrix Weyl
open scoped Classical

theorem flipped_register_along {X Y K : Type} [Field K] [Nonempty X]
    {ν : Descent.Place K} {n m : ℕ} (side : Bool)
    (p : X ≃ Y) (hp : ∀ x, HEq (p x) x) (hm : n = m)
    {Q : Fin n → Relay.Label X ℂ} {R : Fin m → Relay.Label Y ℂ}
    (h : HEq Q (fun j => orientLabel side (R j)))
    (U : Fin n → Relay.Label X K) (along : ∀ i, Along ν (Q i) (U i)) :
    ∃ e : Fin m ≃ Fin n,∀ j, Along ν (R j)
      (reframe p.symm (fun i => orientLabel side (U i)) (e j)) := by
  subst m
  have ht : Y = X := type_eq_of_heq (hp (Classical.arbitrary X))
  subst Y
  have ep : p = Equiv.refl X := Equiv.ext fun x => eq_of_heq (hp x)
  subst p
  obtain rfl := eq_of_heq h
  refine ⟨Equiv.refl _,fun j => ?_⟩
  obtain ⟨A,a,b⟩ := along j
  cases side
  · exact ⟨A,a,b⟩
  · refine ⟨A.submatrix Prod.swap Prod.swap,?_,?_⟩
    · exact congrArg (fun M : Relay.Label X ℂ => M.submatrix Prod.swap Prod.swap) a
    · exact congrArg (fun M : Relay.Label X K => M.submatrix Prod.swap Prod.swap) b

end Holant.Oracle.Chart.Transfer

namespace Holant.Many.Restart.EmpiricalScan.Placed
open Matrix Pauli Cook.Directed Channel Gauge Channel.Filtration
open Channel.Filtration.Physical (Input)
open Pauli.Sites.Selection Oracle.Chart Oracle.Chart.Weyl Oracle.Chart.Transfer
open scoped Classical

variable {C D W k : Type} [Field k] [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype W] [DecidableEq W]
  {I : W → Type} [∀ u,Fintype (I u)] [∀ u,DecidableEq (I u)]
  {v : Descent.Place k} {pin : (Σ u,I u) ≃ C × Bool} {X : Input v.A D I}
  {d : Data v pin X} {b : ℕ} {s : EmpiricalScan d b} {M : FiniteForm.Menu} (P : s.Placed M)

theorem headRow_along {x y : s.Selection.Point}
    (hx : s.Selection.witnessed x) (hy : s.Selection.witnessed y)
    (side : Bool) (incidence : if side then
      ∃ U : Matrix (SpaceAt y) (SpaceAt x) ℂ, s.Selection.Wire y x U else x = y)
    (p : SpaceAt x ≃ SpaceAt y) (hp : ∀ z,HEq (p z) z)
    (U : Fin (P.packet x hx).n → Relay.Label (SpaceAt x) k)
    (along : ∀ j, Along v (P.rowRegister x hx j) (U j)) :
    ∃ e : Fin (P.packet y hy).n ≃ Fin (P.packet x hx).n, ∀ j,
      Along v (P.rowRegister y hy j) (reframe p.symm (fun i => orientLabel side (U i)) (e j)) := by
  have h : HEq (P.rowRegister x hx) (fun j => orientLabel side (P.rowRegister y hy j)) := by
    cases side
    · change x = y at incidence
      subst y
      rfl
    · obtain ⟨Z,g⟩ := incidence
      exact P.rowRegister_along_wire g hy
  exact flipped_register_along side p hp (P.register_count_reindex p hx hy) h U along

end Holant.Many.Restart.EmpiricalScan.Placed
