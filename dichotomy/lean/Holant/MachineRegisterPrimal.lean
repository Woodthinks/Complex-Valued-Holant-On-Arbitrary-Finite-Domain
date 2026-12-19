import Holant.MachineRegisterCertified
import Holant.MachineRegisterTile

/-!
# Computing from the primal entries

An arbitrary common change of coordinates at either side of the
descent preserves the local certificate. A nonzero scalar may also
be moved to any other factor in a product decomposition.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Holant.Oracle.Chart.Weyl
open Matrix Quadratic
variable {K I : Type} [Field K] [Fintype I] [DecidableEq I]
  {D J L : I → Type} [∀ i, Fintype (D i)]
  {Q : ∀ i, J i → Matrix (D i × D i) (D i × D i) K}
  {f : (∀ i, D i) → K}

theorem Tested.scale (h : Tested Q f) {a : K} (ha : a ≠ 0) : Tested Q (a • f) := by
  obtain ⟨g,hg,hf⟩ := h
  refine ⟨a⁻¹ • g,hg.scale (inv_mul_cancel₀ ha),?_⟩
  rw [smul_dotProduct,dotProduct_smul,smul_smul,inv_mul_cancel₀ ha,one_smul,hf]

theorem Tested.cancel {a : K} (h : Tested Q (a • f)) : Tested Q f := by
  have ha : a ≠ 0 := by
    rintro rfl
    obtain ⟨g,_,hg⟩ := h
    simp at hg
  have z := h.scale (inv_ne_zero ha)
  rwa [inv_smul_smul₀ ha] at z

theorem Tested.gauge [∀ i, DecidableEq (D i)] (h : Tested Q f)
    {U V : ∀ i, Matrix (D i) (D i) K}
    (uv : ∀ i, U i * V i = 1) (vu : ∀ i, V i * U i = 1) :
    Tested (moved U V Q) (kron U *ᵥ f) := by
  obtain ⟨g,hg,hf⟩ := h
  refine ⟨g ᵥ* kron V,hg.gauge uv vu,?_⟩
  rw [← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,kron_mul]
  simp only [vu,kron_one,Matrix.one_mulVec,hf]

theorem Tested.relabel [∀ i, Nonempty (J i)] (h : Tested Q f)
    {Q' : ∀ i, L i → Matrix (D i × D i) (D i × D i) K}
    (p : ∀ i j, Q' i j = 0 ∨ ∃ t, Q' i j = Q i t) : Tested Q' f := by
  obtain ⟨g,hg,hf⟩ := h
  exact ⟨g,hg.relabel p,hf⟩

end Holant.Oracle.Chart.Weyl

namespace Holant.Quadratic.Mixed.WeylNetwork.Source
open Oracle

variable {X : Type} {enc : X → Word} {K Ω : X → Type}
  [∀ x, Field (K x)] [∀ x, Fintype (K x)] [∀ x, Field (Ω x)]
  [∀ x, Algebra (K x) (Ω x)] [∀ x, IsAlgClosed (Ω x)]
  {d w : ℕ} {e : Index K} {R : ∀ x, Source (K x)}
  {p : X → ℕ} [∀ x, Fact (p x).Prime] [∀ x, CharP (K x) (p x)]

theorem Access.primal (z : Access enc e R)
    (h : ∀ x, (R x).Certified d w (Ω x))
    (obs : Observed enc e R) (ops : e.RingOps false (fun _ => True) enc)
    (hp : ∀ x, d < p x) :
    e.Item false (fun _ => True) enc (fun x => (R x).value) := by
  choose g hg using fun x => (h x).fill
  let A := fun x => { R x with g := g x }
  have a : Access enc e A := ⟨z.wires,z.gates,z.width,z.arity,z.endAt,z.scalar,z.ket⟩
  exact a.compute hg obs ops hp

end Holant.Quadratic.Mixed.WeylNetwork.Source
