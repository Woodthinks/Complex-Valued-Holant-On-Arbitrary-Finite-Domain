import Holant.PackedTerminalSectors
import Holant.PackedSectorOrbit

/-! Contracting the two rectangular frames is the same as inserting
their product at the physical wire. This works for empty sectors too. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Channel.Filtration.Data
open Matrix Physical Oracle.Chart.Weyl
open scoped Classical

variable {D L : Type} [Fintype D] [Field L] (s : Data D) (φ : s.K →+* L)
  {J : s.C → Type} {B : ∀ e,J e → Type} [∀ e j,Fintype (B e j)]
  (U : ∀ e j,Matrix D (B e j) L) (V : ∀ e j,Matrix (B e j) D L)

theorem terminalSectorValue_trace (q : ∀ e,J e) :
    s.terminalSectorValue φ U V q =
      Packed.sectorTrace (fun e => U e (q e) * V e (q e))
        (Physical.pack s.pin (fun v x => φ (s.table v x))) := by
  let coords : ((s.C → D) × (s.C → D)) ≃ (∀ v,s.I v → D) :=
    (Equiv.prodComm _ _).trans (Packed.pairOf.symm.trans (Physical.layout s.pin D))
  let payload (x : ∀ v,s.I v → D) := ∏ v,φ (s.table v (x v))
  let edgeWeight (z : ∀ e,B e (q e)) (x : ∀ v,s.I v → D) :=
    ∏ v,∏ i,incidenceWrite s.pin (fun e => U e (q e)) (fun e => V e (q e)) v i
      (z (edge s.pin v i)) (x v i)
  have readAt (a b : s.C → D) (v : s.W) (i : s.I v) :
      coords (a,b) v i = if dual s.pin v i then a (edge s.pin v i) else b (edge s.pin v i) := rfl
  have weights (z : ∀ e,B e (q e)) (a b : s.C → D) :
      edgeWeight z (coords (a,b)) =
        ∏ e,U e (q e) (a e) (z e) * V e (q e) (z e) (b e) := by
    let W (c : s.C × Bool) :=
      if c.2 then U c.1 (q c.1) (a c.1) (z c.1)
      else V c.1 (q c.1) (z c.1) (b c.1)
    calc
      _ = ∏ r : (Σ v,s.I v), W (s.pin r) := by
        unfold edgeWeight
        rw [Fintype.prod_sigma]
        apply Finset.prod_congr rfl
        intro v _
        apply Finset.prod_congr rfl
        intro i _
        rw [readAt]
        change (if dual s.pin v i then (U _ (q _))ᵀ else V _ (q _)) _ _ = _
        cases side : (s.pin ⟨v,i⟩).2 <;> simp [W,edge,dual,side]
      _ = _ := by
        rw [s.pin.prod_comp,Fintype.prod_prod_type]
        simp only [W,Fintype.prod_bool,ite_true,Bool.false_eq_true,ite_false]
  calc
    _ = ∑ z : ∀ e,B e (q e), ∑ x : ∀ v,s.I v → D, edgeWeight z x * payload x := by
      unfold terminalSectorValue terminalSectorTable compressActive
      apply Finset.sum_congr rfl
      intro z _
      simp only [Matrix.mulVec,dotProduct,kron,Matrix.of_apply]
      rw [Fintype.prod_sum]
      exact Finset.sum_congr rfl fun x _ => Finset.prod_mul_distrib
    _ = ∑ x : ∀ v,s.I v → D, (∑ z : ∀ e,B e (q e), edgeWeight z x) * payload x := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = ∑ a : s.C → D,∑ b : s.C → D,
        (∏ e,(U e (q e) * V e (q e)) (a e) (b e)) *
          Physical.pack s.pin (fun v x => φ (s.table v x)) (Packed.pairOf.symm (b,a)) := by
      rw [← coords.sum_comp,Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      simp_rw [weights]
      congr 1
      simp only [Matrix.mul_apply,Fintype.prod_sum]
    _ = _ := by
      simp only [Packed.sectorTrace,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,kron,Matrix.of_apply,
        Packed.operator]

end Holant.Channel.Filtration.Data
