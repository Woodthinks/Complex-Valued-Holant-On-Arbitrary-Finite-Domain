import Holant.PackedRecoveredSector

/-! Numerical sector frames recover the local fibre tables in the typed
chart by the exact opposite incidence changes. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section

namespace Holant.Channel.Filtration.Data
open Matrix Oracle.Chart.Weyl
open scoped Classical

variable {D : Type} [Fintype D] (d : Data D) (b : d.C → D) {A : d.C → Type}
  [∀ e, Fintype (A e)]
  (U : ∀ e, Matrix (d.FibreSlot b e) (A e) d.K)
  (V : ∀ e, Matrix (A e) (d.FibreSlot b e) d.K)

/-- A physical expansion in paired frames uniquely determines its local
coefficients. Applying the Kronecker product of the left inverses reads
those coefficients without running another frame search. -/
theorem compressSector_of_expansion (vu : ∀ e, V e * U e = 1)
    (v : d.W) (m : (∀ i : d.I v, A (Physical.edge d.pin v i)) → d.K)
    (printed : d.sectorTable b v = kron (d.readFrame b U V v) *ᵥ m) :
    d.compressSector b U V v = m := by
  have hp (i : d.I v) : d.writeFrame b U V v i * d.readFrame b U V v i = 1 := by
    unfold writeFrame readFrame
    split_ifs
    · rw [← Matrix.transpose_mul,vu,Matrix.transpose_one]
    · exact vu _
  rw [compressSector,printed,Matrix.mulVec_mulVec,kron_mul]
  rw [show (fun i => d.writeFrame b U V v i * d.readFrame b U V v i) = fun _ => 1 from funext hp]
  rw [kron_one,Matrix.one_mulVec]

end Holant.Channel.Filtration.Data

namespace Holant.Quadratic.Mixed.WeylNetwork.Fibre.SectorWiring
open Matrix Channel.Filtration Oracle.Chart.Weyl
open scoped Classical

variable {D : Type} [Fintype D] {d : Data D} {B : Fibre d.K} {A H : d.C → Type}
  [∀ e, Fintype (A e)] [∀ e, Fintype (H e)] (L : SectorWiring B H) (o : L.Oriented)
  (b : d.C → D) (P : ∀ e, Fiber.Array d.K (d.label e))
  (U : ∀ e, Matrix D (A e) d.K) (V : ∀ e, Matrix (A e) D d.K)
  (W : ∀ e, Matrix (d.FibreSlot b e) (H e) d.K)
  (Z : ∀ e, Matrix (H e) (d.FibreSlot b e) d.K)

/-- Recover a typed solver fibre from the numerical local coefficients.
Each sector uses the same recovered frames at both ends of every wire. -/
def inTypedChart : Fibre d.K :=
  L.extract o fun v =>
    kron (d.sectorFrameChange b (scopedRead b U) (scopedWrite b V) W Z v) *ᵥ
      d.compressSector b (scopedRead b U) (scopedWrite b V) v

theorem inTypedChart_data (uv : ∀ e, U e * V e = Fiber.padBlock (d.label e) (b e) (P e (b e)))
    (vu : ∀ e, V e * U e = 1) (wz : ∀ e, W e * Z e = P e (b e)) (zw : ∀ e, Z e * W e = 1)
    (model : ∀ v, d.sectorTable b (L.vertex v) =
      kron (d.readFrame b W Z (L.vertex v)) *ᵥ L.vertexTable v) :
    (L.inTypedChart o b U V W Z).data = B.data := by
  have frames (e : d.C) := Fiber.padBlock_restrict (d.label e) (b e) (P e (b e)) (uv e) (vu e)
  funext v r x y
  let a := (L.coordinates o v).symm (r,x,y)
  change (kron (d.sectorFrameChange b (scopedRead b U) (scopedWrite b V) W Z (L.vertex v)) *ᵥ
    d.compressSector b (scopedRead b U) (scopedWrite b V) (L.vertex v)) a = B.data v r x y
  rw [← d.compressSector_frame_change b (scopedRead b U) (scopedWrite b V) W Z
    (fun e => P e (b e)) (fun e => (frames e).1) (fun e => (frames e).2) wz zw]
  rw [d.compressSector_of_expansion b W Z zw _ _ (model v)]
  have labels : (L.coordinates o v) a = (r,x,y) := (L.coordinates o v).apply_symm_apply (r,x,y)
  exact (L.coordinates_read o v a).symm.trans
    (congrArg (Rigid.Pieces.head (B.data v)) labels)

end Holant.Quadratic.Mixed.WeylNetwork.Fibre.SectorWiring
