import Holant.MachineFibreColumnRead

/-! Incidence orientation changes the order of the two tensor arguments.
The numerical column has the same projective weight in either order. -/
set_option autoImplicit false
set_option maxHeartbeats 180000
noncomputable section

namespace Holant.Quadratic.Mixed.WeylNetwork.Fibre
open Matrix Oracle.Tour
open scoped Classical
attribute [local instance] Quadratic.Mixed.portFinite Quadratic.Mixed.portDecidable

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (B : Fibre K)
  {letters : End B.n → Type} (number : ∀ s,letters s ≃ Fin (B.w s.1))
  (i : B.Order) (tile : TerminalComparison B Ω i.1)

def orientedEntry (b : Bool) :
    letters (B.ports (i,b)) → letters (Pairing.flip (B.ports (i,!b))) → Ω :=
  match b with
  | false => fun a c => tile.localFactor.pure i.2
      (number (Pairing.flip (B.ports (i,true))) c) (number (B.ports (i,false)) a)
  | true => fun a c => tile.localFactor.pure i.2
      (number (B.ports (i,true)) a) (number (Pairing.flip (B.ports (i,false))) c)

end Holant.Quadratic.Mixed.WeylNetwork.Fibre

namespace Holant.Channel.Filtration.Data.PhysicalLayout.HeadPacketReads
open Matrix Oracle Oracle.Tour Quadratic.Mixed.WeylNetwork
open scoped Classical

variable {K U V R S : Type} [Field K]

theorem column_submatrix_live [Nonempty U] [Fintype U] [DecidableEq U]
    (M : Matrix U V K) (align : U ≃ V) (N : Matrix U U K)
    (inv : M.submatrix id align * N = 1) (a : R ≃ U) (b : S ≃ V) :
    M.submatrix a b ≠ 0 := by
  intro dead
  have zero : M = 0 := by
    ext x y
    obtain ⟨i,rfl⟩ := a.surjective x
    obtain ⟨j,rfl⟩ := b.surjective y
    exact congrArg (fun Z => Z i j) dead
  rw [zero] at inv
  change (0 : Matrix U U K) * N = 1 at inv
  rw [Matrix.zero_mul] at inv
  exact zero_ne_one inv

end Holant.Channel.Filtration.Data.PhysicalLayout.HeadPacketReads
