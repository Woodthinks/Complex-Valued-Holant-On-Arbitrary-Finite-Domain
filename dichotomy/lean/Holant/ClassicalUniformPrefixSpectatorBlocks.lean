import Holant.ClassicalUniformPrefixSpectator
import Holant.ClassicalUniformPrefixKraus

/-! A normalized matched model carried by the doubled old support
has one full sector on the distinguished matrix space. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Change
open Matrix Channel Mixing
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {X Y A : Type} [Fintype X] [Fintype Y] [Fintype A]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A]


open MatchedSpace

def spectatorEmbedding (V : Matrix (X × Y) A ℂ) :
    Matrix ((X × X) × (Y × Y)) (A × A) ℂ :=
  (paired V V).submatrix (weave X X Y Y) (Equiv.refl _)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
theorem spectator_embedding_view (V : Matrix (X × Y) A ℂ) (z : A × A → ℂ)
    (p : (X × X) × (Y × Y)) :
    ((spectatorEmbedding V).mulVecLin z) p = spectatorView V z p.1 p.2 := rfl

theorem spectator_blocks (V : Matrix (X × Y) A ℂ) (D : Op A)
    (sat : (right (expand V D)).rank = Fintype.card X * Fintype.card A)
    (N : Blocks (X × X) (Y × Y)) (T : Op (A × A)) {c : ℂ}
    (rho : N.rho = c • expand (spectatorEmbedding V) T) (i : Fin N.n) :
    block N i = 1 := by
  obtain ⟨b⟩ := amplitude_nonempty (N.beta i)
  obtain ⟨e⟩ := amplitude_nonempty (N.theta i)
  let s : N.BC := ⟨i,b,e⟩
  refine spectator_stabilizer V D sat (N.kraus s) (kraus_ne_zero N s) ?_ (block N i)
    (block_kraus N s)
  have h := kraus_mem N s
  rw [rho,Channel.expand,Matrix.mul_assoc,← Matrix.mul_smul,Matrix.mulVecLin_mul] at h
  obtain ⟨v,hv⟩ := h
  let R := spectatorEmbedding V
  refine ⟨(c • (T * Rᴴ)).mulVecLin v,?_⟩
  ext x y
  exact (congrFun hv (x,y)).symm

end Holant.Pauli.Change
