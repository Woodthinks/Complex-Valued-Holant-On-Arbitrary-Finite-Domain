import Holant.MachineWeylTable
import Holant.MachineWiringPhysical

/-!
# Loading local search tables into a register

The search catalogues may use any common upper bound on the slot
dimensions. The field characteristic exceeds this bound. This proves
the two nonvanishing tests needed by the phase solver.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Quadratic.Mixed.WeylNetwork
open Matrix Oracle.Chart.Weyl
attribute [local instance] portFinite portDecidable portGroup

structure Setup (d : ℕ) (k : Type) [Field k] where
  v : ℕ
  n : ℕ
  r : Fin v → ℕ
  p : Wiring r n
  D : Fin n → Type
  I : Fin n → Type
  [df : ∀ e, Fintype (D e)]
  [de : ∀ e, DecidableEq (D e)]
  Q : ∀ e, I e → Matrix (D e × D e) (D e × D e) k
  table : ∀ e, Table d (D e) k
  fits : ∀ e, (table e).Fits (Q e)
  f : ∀ a, State p D a → k
  g : ∀ a, State p D a → k
  norm : ∀ a, g a ⬝ᵥ f a = 1
  tested : ∀ a, ProductTest (resolution p Q a) (f a) (g a)
  scale : Fin v → k
  live : ∀ a, scale a ≠ 0
  units : ∀ i : Catalogue d, (Fintype.card i.T : k) ≠ 0

attribute [instance] Setup.df Setup.de
namespace Setup
variable {k : Type} [Field k] {d p : ℕ} (S : Setup d k)

theorem large [CharP k p] (hp : d < p) (i : Catalogue d) :
    (Fintype.card i.T : k) ≠ 0 := by
  intro h
  exact hp.not_ge ((Nat.le_of_dvd Fintype.card_pos ((CharP.cast_eq_zero_iff k p _).mp h)).trans i.bound)

def register : Register k where
  v := S.v
  n := S.n
  r := S.r
  p := S.p
  D := S.D
  I := S.I
  G := fun e => (S.table e).tag.1.T
  B := fun e => (S.table e).tag.2.T
  Q := S.Q
  U := fun e => (S.table e).U
  V := fun e => (S.table e).V
  P := fun e => (S.table e).P
  fitted := S.fits
  f := S.f
  g := S.g
  norm := S.norm
  tested := S.tested
  scale := S.scale
  live := S.live
  hD := fun _ => S.units _
  hB := fun _ => S.units _

theorem small (i : Fin S.register.n) : Fintype.card (S.register.G i) ≤ d :=
  (S.table i).tag.1.bound

theorem bound (i : Fin S.register.v) :
    Fintype.card (State S.register.p S.register.G i) ≤ d ^ S.register.r i := by
  rw [Fintype.card_pi]
  apply le_trans (b := ∏ _ : Fin (S.register.r i), d)
  · exact Finset.prod_le_prod fun _ _ => S.small _
  simp

end Setup
end Holant.Quadratic.Mixed.WeylNetwork
