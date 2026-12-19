import Holant.SixClosure
import Holant.SixBlock
import Holant.PlacementCone
import Holant.ChannelSupport

/-! Enlarge the alphabet at its original ports by all six-copy-compatible
operators. Every diagram over the new alphabet still satisfies the test. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Six
open Channel Cook.Directed Matrix Interpolation
open scoped Classical MatrixOrder ComplexOrder Kronecker
variable {C D X Y : Type} [Fintype C] [DecidableEq C] [Fintype D]
    {A B : Bundle C} {S : Set (Gate A D)}


def enlarge (S : Set (Gate A D)) : Set (Gate A D) := {M | Has {N | OpenCone S A N} M}

theorem includes : S ⊆ enlarge S := fun _ h => has ((one_shape h).openCone)

theorem included {M : Gate B D} (hm : OpenCone S B M) : OpenCone (enlarge S) B M :=
  OpenCone.substitute (fun _ h => (one_shape (includes h)).openCone) hm

theorem enlarged_adj [DecidableEq D] (H : Pauli.Physical S) :
    ∀ M ∈ enlarge S, OpenCone (enlarge S) A Mᴴ := by
  intro M h
  apply Shape.openCone
  apply one_shape
  exact Has.anti h Matrix.conjTranspose Matrix.conjTranspose_add Matrix.conjTranspose_smul
    (fun _ g => has (OpenCone.adjoint g H.adjoint))

theorem enlarged_cone [Fintype X] {P : Placement C D X} {M : Op X}
    (hm : P.Allows (enlarge S) M) :
    pack M ∈ cone (pack '' {N | Has {L | P.Allows S L} N}) := by
  have h := P.decode_cone hm
  rw [P.decode_encode] at h
  apply cone_mono _ h
  rintro _ ⟨_,⟨_,⟨W,hW,E,G,hG,rfl⟩,rfl⟩,rfl⟩
  let L : Gate P.bundle D →ₗ[ℂ] Op X :=
    { toFun := P.decode
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hk := block_open (S := S) G hG
  apply subset_cone
  refine ⟨P.decode _,Has.linear hk L ?_,rfl⟩
  intro a ha
  apply has
  change P.Allows S (P.decode a)
  rwa [Placement.Allows,P.encode_decode]

variable [DecidableEq D] [Nonempty D]

theorem enlarged_physical (H : Pauli.Physical S) : Pauli.Physical (enlarge S) := by
  have hi := includes H.identity
  let R := Rules.given hi H.ports (enlarged_adj H)
  have h : R.tests := by
    intro I J _ _ P Q M hm
    exact Rules.mix_closed (Rules.tests_given H) (P := P) (Q := Q) (enlarged_cone hm)
  have hp : R.powers := by
    intro I _ _ P M g hm t
    exact allows_powers hm (powerAt_hull g t)
  have hs : R.scales := by
    intro I P M hm a
    exact OpenCone.smul hm a
  refine ⟨hi,H.ports,enlarged_adj H,?_⟩
  intro I J _ _ P Q M hm
  exact Rules.positive h hp hs (P := P) (Q := Q) hm

end Holant.Six
