import Holant.MachineScanMaskCode
import Holant.ClassicalLiftBlock
import Holant.MachineTraceRead

/-! The terminal page contains the exchange gate of each position.
After selecting one occupied sector, its reshuffle is a scalar multiple
of the corresponding matrix-space projector. The scalar can be read
from the traces before and after squaring that reshuffle. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Holant.Oracle.Chart.Transfer
open Matrix
open scoped Kronecker

variable {A B K : Type} [Field K]

def turnExchange (T : Matrix (A × A) (A × A) K) : Matrix (A × A) (A × A) K :=
  Matrix.of fun p q => T (p.1,q.2) (p.2,q.1)

def normalizeExchange [Fintype A] (H : Matrix (A × A) (A × A) K) :=
  (H.trace / (H * H).trace) • H

def slotProjector [Fintype A] (P : Matrix A A K) (T : Matrix (A × A) (A × A) K) :=
  normalizeExchange (turnExchange ((P ⊗ₖ P) * T))

theorem normalizeExchange_smul [Fintype A] {Q : Matrix (A × A) (A × A) K}
    {m : K} (hm : m ≠ 0) (hq : Q * Q = Q) (ht : Q.trace ≠ 0) : normalizeExchange (m • Q) = Q := by
  rw [normalizeExchange,Matrix.smul_mul,Matrix.mul_smul,hq,Matrix.trace_smul,Matrix.trace_smul,
    Matrix.trace_smul,smul_eq_mul,smul_eq_mul,smul_smul]
  have e : m * Q.trace / (m * (m * Q.trace)) * m = 1 := by
    field_simp [hm,ht]
  rw [e,one_smul]

theorem projector_of_exchange [Fintype A] {P : Matrix A A K} {T Q : Matrix (A × A) (A × A) K}
    {m : K} (hm : m ≠ 0) (hq : Q * Q = Q) (ht : Q.trace ≠ 0)
    (h : turnExchange ((P ⊗ₖ P) * T) = m • Q) :
    slotProjector P T = Q := by
  rw [slotProjector,h,normalizeExchange_smul hm hq ht]

theorem turnExchange_map {L : Type} [Field L] (u : K →+* L)
    (T : Matrix (A × A) (A × A) K) : (turnExchange T).map u = turnExchange (T.map u) := rfl

theorem turnExchange_push [Fintype A] [Fintype B]
    (U : Matrix B A K) (V : Matrix A B K) (T : Matrix (A × A) (A × A) K) :
    turnExchange ((U ⊗ₖ U) * T * (V ⊗ₖ V)) =
      (U ⊗ₖ Vᵀ) * turnExchange T * (V ⊗ₖ Uᵀ) := by
  let e : ((A × A) × (A × A)) ≃ ((A × A) × (A × A)) := {
    toFun x := ((x.1.2,x.2.2),(x.2.1,x.1.1))
    invFun x := ((x.2.2,x.1.1),(x.2.1,x.1.2))
    left_inv _ := rfl
    right_inv _ := rfl }
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [turnExchange,Matrix.of_apply,Matrix.mul_apply,Matrix.kroneckerMap_apply,Matrix.transpose_apply,
    Finset.sum_mul]
  rw [← Fintype.sum_prod_type',← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e _ _ fun x => by
    dsimp only [e,Equiv.coe_fn_mk]
    ring

theorem slotProjector_read {X : Type} {enc : X → Oracle.Word} {K : X → Type}
    [∀ x, Field (K x)] {e : Oracle.Index K} [Fintype A]
    (g : e.RingOps false (fun _ => True) enc) {P : ∀ x, Matrix A A (K x)}
    {T : ∀ x, Matrix (A × A) (A × A) (K x)}
    (hp : MatRead enc e P) (ht : MatRead enc e T) :
    MatRead enc e (fun x => slotProjector (P x) (T x)) := by
  have h := MatRead.mul g (MatRead.pair g hp hp) ht
  let H (x : X) := turnExchange ((P x ⊗ₖ P x) * T x)
  have hH : MatRead enc e H := fun i j => h (i.1,j.2) (i.2,j.1)
  exact MatRead.smul g hH (g.div (MatRead.trace g hH) (MatRead.trace g (MatRead.mul g hH hH)))

theorem Page.read_slotProjector {X : Type} {enc : X → Oracle.Word} {K : X → Type}
    [∀ x, Field (K x)] {e : Oracle.Index K} [Fintype A] {n : ℕ}
    (g : e.RingOps false (fun _ => True) enc) {P : ∀ x, Matrix A A (K x)}
    {q : ∀ x, Page n A (K x)} {i : X → Fin n}
    (hp : MatRead enc e P) (hq : Tape enc (Page.name e) q)
    (hi : Counts enc (fun x => (i x).val)) :
    MatRead enc e (fun x => slotProjector (P x) ((q x).cell (i x))) :=
  slotProjector_read g hp (Page.read_cell hq hi)

end Holant.Oracle.Chart.Transfer
