import Holant.MachineWeylSpecialization
import Holant.MachineWeylDimension

/-!
# Exact dimensions of a physical chart

Interchanging the two isotropic subgroups gives Fourier separation
in the second direction as well. Each therefore has the dimension
of the physical index. This fixes the search bound without knowing
the abstract type of either group.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Pauli
open Matrix Quadratic Oracle.Chart
variable {G X : Type} [Fintype G] [AddCommGroup G] [Fintype X] [DecidableEq X] [Nonempty X]

def Planes.exchange {P : Characters G G ℂ} (M : Planes P) : Planes P where
  L := M.T
  T := M.L
  left := M.right
  right := M.left
  span := fun z => by
    obtain ⟨l,hl,t,ht,e⟩ := M.span z
    exact ⟨t,ht,l,hl,(add_comm t l).trans e⟩

namespace Projective.Weyl

variable {T : Projective X G} {M : Planes T.chars} (W : T.Weyl M)
  [Fintype M.T] [Fintype M.L] [DecidableEq M.T]

include W in
theorem sizes : Fintype.card M.T = Fintype.card X ∧ Fintype.card M.L = Fintype.card X := by
  have ht := W.fitted.card
  have hl : Fintype.card M.T ≤ Fintype.card M.L :=
    Oracle.Chart.Weyl.lower M.chars (by exact_mod_cast Fintype.card_pos.ne')
  have hr : Fintype.card M.L ≤ Fintype.card M.T :=
    Oracle.Chart.Weyl.lower M.exchange.chars (by exact_mod_cast Fintype.card_pos.ne')
  exact ⟨ht,(le_antisymm hr hl).trans ht⟩

include W in
theorem applicable {U V : Matrix X X ℂ} (uv : U * V = 1) (vu : V * U = 1) :
    Oracle.Chart.Weyl.Applicable (Fintype.card X)
      (fun i => Stack.action U V * T.lineProjector i * Stack.action V U) :=
  ⟨M.T,M.L,_,_,_,_,_,W.sizes.1.le,W.sizes.2.le,_,_,_,W.gauge uv vu⟩

end Projective.Weyl
end Holant.Pauli
