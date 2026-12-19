import Holant.SixLift
import Holant.SixFiniteSpace

/-! Saturation at the original boundary. The maximality argument uses
only the finite dimension of the six-copy moment span. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Six
open Channel Cook.Directed Matrix Interpolation
open scoped Classical MatrixOrder ComplexOrder Kronecker
variable {C D X Y : Type} [Fintype C] [DecidableEq C] [Fintype D]
    {A B : Bundle C} {S : Set (Gate A D)}


def Complete (S : Set (Gate A D)) : Prop :=
  ∀ M, Has {N | OpenCone S A N} M → M ∈ S

theorem maximize [DecidableEq D] [Nonempty D] (H : Pauli.Physical S) :
    ∃ T : Set (Gate A D), S ⊆ T ∧ Pauli.Physical T ∧ Complete T := by
  let P (T : Set (Gate A D)) := S ⊆ T ∧ Pauli.Physical T
  let F (T : Set (Gate A D)) := {N | OpenCone T A N}
  obtain ⟨T,⟨ht,hp⟩,hmax⟩ := maximal_space P F S ⟨le_rfl,H⟩
  have ha := enlarged_physical hp
  have hb := ht.trans includes
  have he := hmax (enlarge T) ⟨hb,ha⟩ (fun _ h => included h)
  refine ⟨enlarge T,hb,ha,?_⟩
  intro M hm
  change moment M ∈ space (F T)
  rw [he]
  exact hm

theorem Complete.allows (h : Complete S) {M : Gate A D} (hm : OpenCone S A M) : M ∈ S :=
  h M (has hm)

end Holant.Six
