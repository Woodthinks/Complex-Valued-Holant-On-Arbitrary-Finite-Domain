import Holant.SixMaximal
import Holant.ClassicalSites

/-! A chosen saturated physical extension preserves the actual kets,
placements, local scalars and graph. Only the allowed tests grow. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Six
open Channel Cook.Directed Matrix Interpolation
open scoped Classical MatrixOrder ComplexOrder Kronecker
variable {C D X Y : Type} [Fintype C] [DecidableEq C] [Fintype D]
    {A B : Bundle C} {S : Set (Gate A D)}

variable [DecidableEq D] [Nonempty D]

def pool (H : Pauli.Physical S) := Classical.choose (maximize H)

variable (H : Pauli.Physical S)

theorem sub_pool : S ⊆ pool H := (Classical.choose_spec (maximize H)).1

theorem pool_valid : Pauli.Physical (pool H) :=
  (Classical.choose_spec (maximize H)).2.1

theorem pool_complete : Complete (pool H) :=
  (Classical.choose_spec (maximize H)).2.2

theorem pool_open {M : Gate B D} (hm : OpenCone S B M) : OpenCone (pool H) B M :=
  OpenCone.substitute (fun _ h => (one_shape (sub_pool H h)).openCone) hm

def pooled {V : Type} {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
    {K : (Σ v, I v) → Type} [∀ p, Fintype (K p)] [∀ p, Nonempty (K p)]
    (N : Pauli.Sites S I K) : Pauli.Sites (pool H) I K where
  σ := N.σ
  invol := N.invol
  free := N.free
  e := N.e
  cycle := N.cycle
  P := N.P
  dual := N.dual
  ket := N.ket
  live := N.live
  available v := pool_open H (N.available v)
  balanced := N.balanced

end Holant.Six
