import Holant.ChannelFlagDeform
import Holant.ChannelFlagPriceGate
import Holant.ChannelFlagMasked

/-!
# The simultaneous gate realizes the padded deletion

In rotated coordinates each available end gate is a coordinate mask.
The product over a vertex is exactly its keep predicate. The global
change acting on all these gated vertices is the original extension
of the rotated bases.
-/

set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace Holant.Pauli.Sites.Toral
open Matrix Channel Cook.Directed Conditional Change Assembly Gauge
open Holant.Pauli.Torus Holant.Cartan.Network
open scoped MatrixOrder ComplexOrder Kronecker Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {A : Cook.Directed.Bundle C} {S : Set (Gate A D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  [Nonempty D] {N : Sites S I (fun _ => D)} (r : N.Toral)
  {J : Type} [Fintype J] {pin : (Σ v,I v) ≃ J × Bool}
  {s : (Σ v,r.tuples v) → ℚ} (H : (r.P pin).Selection (r.prices pin) s)

open Channel.Filtration.Physical (kind)
open Many.Restart (deform)
open Finset

def ambientSwitch (p : Σ v,I v) (d : D) : ℂ := if r.priceMask H p d then 1 else 0

variable [DecidableEq D]

omit [Fintype J] in
theorem switch_code (p : Σ v,I v) :
    N.codeMatrix p * Matrix.diagonal (r.switch H p) =
      Matrix.diagonal (r.ambientSwitch H p) * N.codeMatrix p := by
  ext d i
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases e : N.code p i = d
  · simp [codeMatrix,switch,ambientSwitch,e]
  simp [codeMatrix,e]

omit [Fintype J] in
theorem mask_kron (u : V) :
    kron (fun i => Matrix.diagonal (r.ambientSwitch H ⟨u,i⟩)) =
      Matrix.diagonal (fun t => if Descent.keep H u (kind pin (r.name pin) u t)
        then 1 else (0:ℂ)) := by
  ext x y
  rw [kron,Matrix.of_apply]
  by_cases e : x = y
  · subst y
    simp only [Matrix.diagonal_apply_eq,ambientSwitch]
    by_cases ha : Descent.keep H u (kind pin (r.name pin) u x)
    · rw [ite_eq_left ha]
      exact prod_eq_one fun i _ => ite_eq_left (ha i)
    rw [ite_eq_right ha]
    change ¬ ∀ i, r.priceMask H ⟨u,i⟩ (x i) at ha
    obtain ⟨i,hi⟩ := not_forall.mp ha
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  rw [Matrix.diagonal_apply_ne _ e]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp e
  exact prod_eq_zero (mem_univ i) (Matrix.diagonal_apply_ne _ hi)



theorem mask_read {pin : (Σ v,I v) ≃ C × Bool} (H : (r.P pin).Selection (r.prices pin) s)
    (hσ : N.σ = Many.Local.other pin) (he : ∀ p,N.e p = Equiv.refl D) :
    ∃ g : Many.Group C D, Many.Local.act pin g (deform (r.gate H) N.ket) =
      Descent.masked (r.name pin) H (N.pad (N.read r.Q)) := by
  obtain ⟨g,hg⟩ := N.ambient_group pin hσ he r.Q r.frames.2
  refine ⟨g,funext fun u => ?_⟩
  rw [local_kron,deform,← N.read_restore r.Q u,Matrix.mulVec_mulVec,kron_mul]
  rw [Matrix.mulVec_mulVec,kron_mul]
  simp only [Matrix.mul_assoc,r.gate_rotated H]
  simp only [← Matrix.mul_assoc,hg,r.switch_code H]
  rw [← kron_mul,← Matrix.mulVec_mulVec,N.code_pad,r.mask_kron H]
  funext t
  rw [Matrix.mulVec_diagonal,Descent.masked]
  simp only [show (r.P pin).pin = pin from rfl,ite_mul,one_mul,zero_mul]

end Holant.Pauli.Sites.Toral