import Holant.ClassicalArrayTable
import Holant.ClassicalPhysicalSpread

/-!
# Exposing two arbitrary positions on separate copies

Tracing the unused incidences keeps one spectator identity at each
endpoint. The two positions can lie on the same incidence.
-/

set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

namespace Holant.Pauli
namespace Slot

open Matrix Channel Change
open scoped Kronecker Classical MatrixOrder ComplexOrder

variable {X Y A B C D : Type}
  [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [DecidableEq C] [DecidableEq D]
  (U : Matrix X (A × C) ℂ) (V : Matrix Y (B × D) ℂ)

def expose (M : Op (A × B)) := expand (U ⊗ₖ V) (padded C D M)

theorem expose_reverse (M : Op (A × B)) :
    (expose U V M).submatrix (Equiv.prodComm Y X) (Equiv.prodComm Y X) =
      expose V U (M.submatrix (Equiv.prodComm B A) (Equiv.prodComm B A)) := by
  let e := Equiv.prodComm Y X
  let t := Equiv.prodComm (B × D) (A × C)
  have hv : (U ⊗ₖ V).submatrix e t = V ⊗ₖ U := by
    ext ⟨a,b⟩ ⟨x,y⟩
    exact mul_comm _ _
  have hm : (padded C D M).submatrix t t =
      padded D C (M.submatrix (Equiv.prodComm B A) (Equiv.prodComm B A)) := by
    ext ⟨⟨b,d⟩,⟨a,c⟩⟩ ⟨⟨b',d'⟩,⟨a',c'⟩⟩
    exact congrArg (M (a,b) (a',b') * ·)
      (mul_comm ((1 : Op C) c c') ((1 : Op D) d d'))
  rw [expose, Spread.reorder _ _ e t,hv,hm]
  rfl

theorem expose_scalar (M : Op (A × B)) (c : ℂ) :
    expose U V (c • M) = c • expose U V M := by
  unfold expose
  have e : padded C D (c • M) = c • padded C D M := by
    ext ⟨⟨a,x⟩,⟨b,y⟩⟩ ⟨⟨a',x'⟩,⟨b',y'⟩⟩
    exact mul_assoc _ _ _
  rw [e,expand_scalar]

variable {B' : Type} [Fintype B'] (e : B' ≃ B)

theorem expose_reindex (M : Op (A × B)) :
    expose U V M =
      expose U (V.submatrix id (e.prodCongr (Equiv.refl D)))
        (M.submatrix ((Equiv.refl A).prodCongr e) ((Equiv.refl A).prodCongr e)) := by
  let t := (Equiv.refl (A × C)).prodCongr (e.prodCongr (Equiv.refl D))
  have h := Spread.reorder (U ⊗ₖ V) (padded C D M) (Equiv.refl (X × Y)) t
  rw [show (Equiv.refl (X × Y) : X × Y → X × Y) = id from rfl,Matrix.submatrix_id_id] at h
  exact h

end Slot

end Holant.Pauli

