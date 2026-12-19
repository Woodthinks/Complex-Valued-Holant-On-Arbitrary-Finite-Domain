import Holant.PackedFibreExtraction
import Holant.ChannelFlagPinAxis

/-! If the active rectangular frames span each mode of a local tensor,
compression followed by expansion reconstructs its coefficients. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration.Physical
open Matrix Oracle.Chart.Weyl Controlled.Axes
open scoped Classical

variable {K I : Type} [Field K] [Fintype I] [DecidableEq I] {X Y : I → Type}
  [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]

omit [∀ i, Fintype (Y i)] in
private theorem axis_fixes (i : I) (M : Matrix (X i) (X i) K) (f : (∀ j, X j) → K)
    (h : ∀ x, M *ᵥ (fun a => f (Function.update x i a)) = fun a => f (Function.update x i a)) :
    axis i M *ᵥ f = f := by
  funext x
  have hz (y : ∀ j, X j) (hy : y ∉ Set.range (freeze x i)) : axis i M x y * f y = 0 := by
    rw [axis_away i M x y (fun he => hy ⟨y i, by
      funext j
      by_cases e : j = i
      · subst j; exact same x i (y i)
      · rw [within x i (y i) j e,he j e]⟩),zero_mul]
  have hc (a : X i) : axis i M x (freeze x i a) * f (freeze x i a) =
      M (x i) a * f (Function.update x i a) := by
    rw [axis_at i M x (freeze x i a) (fun j hj => (within x i a j hj).symm),same]
    rfl
  change (∑ y, axis i M x y * f y) = f x
  rw [← Fintype.sum_of_injective (freeze x i) (freeze x i).injective _ _ hz (fun a => (hc a).symm)]
  exact (congrFun (h x) (x i)).trans (congrArg f (Function.update_eq_self i x))

omit [∀ i, Fintype (Y i)] in
theorem product_fixes (P : ∀ i, Matrix (X i) (X i) K) (f : (∀ i, X i) → K)
    (h : ∀ i x, P i *ᵥ (fun a => f (Function.update x i a)) = fun a => f (Function.update x i a)) :
    kron P *ᵥ f = f := by
  let cut (s : Finset I) (i : I) := if i ∈ s then P i else 1
  have step (s : Finset I) (i : I) (hi : i ∉ s) :
      kron (cut (insert i s)) = axis i (P i) * kron (cut s) := by
    change kron (cut (insert i s)) = kron (slot i (P i)) * kron (cut s)
    rw [kron_mul]
    congr 1
    funext j
    by_cases e : j = i
    · subst j; simp [cut,slot,hi]
    · simp [cut,slot,e]
  have fixes (s : Finset I) : kron (cut s) *ᵥ f = f := by
    induction s using Finset.induction_on with
    | empty => simp [cut,kron_one]
    | insert i s hi hs => rw [step s i hi,← Matrix.mulVec_mulVec,hs,axis_fixes i (P i) f (h i)]
  simpa only [cut,Finset.mem_univ,ite_true] using fixes Finset.univ

/-- A local tensor can be expanded from the computed compressed entries
if every column of each flattening lies in the corresponding frame image. -/
theorem reconstruct_frames (U : ∀ i, Matrix (X i) (Y i) K) (V : ∀ i, Matrix (Y i) (X i) K)
    (paired : ∀ i, V i * U i = 1) (f : (∀ i, X i) → K)
    (support : ∀ i x, (fun a => f (Function.update x i a)) ∈ (U i).mulVecLin.range) :
    kron U *ᵥ (kron V *ᵥ f) = f := by
  rw [Matrix.mulVec_mulVec,kron_mul]
  apply product_fixes
  intro i x
  obtain ⟨z,hz⟩ := support i x
  change U i *ᵥ z = _ at hz
  rw [← hz,Matrix.mulVec_mulVec,Matrix.mul_assoc,paired,Matrix.mul_one]

end Holant.Channel.Filtration.Physical

namespace Holant.Channel.Filtration.Data
open Matrix Oracle.Chart.Weyl
open scoped Classical

variable {D : Type} [Fintype D] (d : Data D) (b : d.C → D) {A : d.C → Type}
  (U : ∀ e, Matrix (d.FibreSlot b e) (A e) d.K)
  (V : ∀ e, Matrix (A e) (d.FibreSlot b e) d.K)

def readFrame (v : d.W) (i : d.I v) : Matrix
    (d.FibreSlot b (Physical.edge d.pin v i)) (A (Physical.edge d.pin v i)) d.K :=
  if Physical.dual d.pin v i then (V _ )ᵀ else U _

def writeFrame (v : d.W) (i : d.I v) : Matrix
    (A (Physical.edge d.pin v i)) (d.FibreSlot b (Physical.edge d.pin v i)) d.K :=
  if Physical.dual d.pin v i then (U _ )ᵀ else V _

def sectorTable (v : d.W) (x : ∀ i : d.I v, d.FibreSlot b (Physical.edge d.pin v i)) : d.K :=
  d.table v (fun i => Fiber.coord d.K (d.label (Physical.edge d.pin v i))
    (b (Physical.edge d.pin v i)) (x i))

def compressSector (v : d.W) : (∀ i : d.I v, A (Physical.edge d.pin v i)) → d.K :=
  kron (d.writeFrame b U V v) *ᵥ d.sectorTable b v

theorem expand_compressSector [∀ e, Fintype (A e)] (paired : ∀ e, V e * U e = 1)
    (support : ∀ v i x, (fun a => d.sectorTable b v (Function.update x i a)) ∈
      (d.readFrame b U V v i).mulVecLin.range)
    (v : d.W) (x : ∀ i : d.I v, d.FibreSlot b (Physical.edge d.pin v i)) :
    d.sectorTable b v x = ∑ y, d.compressSector b U V v y *
      ∏ i, if Physical.dual d.pin v i then V (Physical.edge d.pin v i) (y i) (x i)
        else U (Physical.edge d.pin v i) (x i) (y i) := by
  have hp (i : d.I v) : d.writeFrame b U V v i * d.readFrame b U V v i = 1 := by
    unfold writeFrame readFrame
    split_ifs
    · rw [← Matrix.transpose_mul,paired,Matrix.transpose_one]
    · exact paired _
  have h := congrFun (Physical.reconstruct_frames (d.readFrame b U V v)
    (d.writeFrame b U V v) hp (d.sectorTable b v) (support v)) x
  rw [← h]
  change (∑ y, kron (d.readFrame b U V v) x y * d.compressSector b U V v y) = _
  apply Finset.sum_congr rfl
  intro y _
  rw [mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  simp only [readFrame]
  split_ifs <;> rfl

end Holant.Channel.Filtration.Data

namespace Holant.Quadratic.Mixed.WeylNetwork.Fibre.SectorWiring
open Channel.Filtration
open scoped Classical

variable {D : Type} [Fintype D] {d : Data D} {B : Fibre d.K} {A : d.C → Type}
  (L : SectorWiring B A)

/-- Active flattening images and paired frames suffice to extract a fibre
whose exact contraction is the original physical sector. -/
theorem extract_supported_sector (o : L.Oriented) [∀ e, Fintype (A e)] (b : d.C → D)
    (U : ∀ e, Matrix (d.FibreSlot b e) (A e) d.K)
    (V : ∀ e, Matrix (A e) (d.FibreSlot b e) d.K)
    (paired : ∀ e, V e * U e = 1)
    (support : ∀ v i x, (fun a => d.sectorTable b v (Function.update x i a)) ∈
      (d.readFrame b U V v i).mulVecLin.range) :
    d.sectorValue b = (L.extract o (d.compressSector b U V)).value :=
  L.extract_sectorValue o b U V paired _ (d.expand_compressSector b U V paired support)

end Holant.Quadratic.Mixed.WeylNetwork.Fibre.SectorWiring
