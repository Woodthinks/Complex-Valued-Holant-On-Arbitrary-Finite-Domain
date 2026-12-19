import Holant.PackedSectorBlocks
import Holant.MachineTerminalFrames

/-! Restrict numerically recovered rectangular frames to one shared wire
sector. Their compressed local coefficients are the tables of the solver
fibre, with the same physical incidence names. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Holant.Channel.Filtration.Fiber
open Matrix
open scoped Classical

variable {D A K : Type} [Fintype D] [DecidableEq D] [Fintype A] [Field K]
  (p : D → D)

def selectBlock (b : D) (P : Matrix (Slot K p b) (Slot K p b) K) : Array K p :=
  fun e => if h : e = b then h.symm ▸ P else 0

def padBlock (b : D) (P : Matrix (Slot K p b) (Slot K p b) K) : Matrix D D K :=
  gather p (selectBlock p b P)

theorem padBlock_entry (b : D) (P : Matrix (Slot K p b) (Slot K p b) K) (i j : Slot K p b) :
    padBlock p b P (coord K p b i) (coord K p b j) = P i j := by
  rw [padBlock,gather_entry]
  simp [selectBlock]

private theorem coord_injective (b : D) : Function.Injective (coord K p b) := by
  intro i j h
  exact eq_of_heq (Sigma.mk.inj_iff.mp ((number K p).symm.injective h)).2

theorem padBlock_zero_row (b : D) (P : Matrix (Slot K p b) (Slot K p b) K) {i : D}
    (hi : i ∉ Set.range (coord K p b)) (j : D) : padBlock p b P i j = 0 := by
  obtain ⟨⟨a,u⟩,rfl⟩ := (number K p).symm.surjective i
  obtain ⟨⟨c,v⟩,rfl⟩ := (number K p).symm.surjective j
  have hab : a ≠ b := fun eq => by subst a; exact hi ⟨u,rfl⟩
  by_cases same : a = c
  · subst c
    change padBlock p b P (coord K p a u) (coord K p a v) = 0
    rw [padBlock,gather_entry]
    simp [selectBlock,hab]
  · by_contra nz
    have h := gather_stays p (selectBlock p b P) _ _ nz
    change p (coord K p a u) = p (coord K p c v) at h
    rw [label K p,label K p] at h
    exact same h

omit [Fintype A] in
theorem padBlock_idempotent (b : D) (P : Matrix (Slot K p b) (Slot K p b) K) (h : P * P = P) :
    padBlock p b P * padBlock p b P = padBlock p b P := by
  rw [padBlock,← gather_mul]
  apply congrArg (gather p)
  funext a
  by_cases eq : a = b
  · subst a
    simp [selectBlock,h]
  · simp [selectBlock,eq]

omit [Fintype A] in
theorem padBlock_masked (P : Array K p) (b i j : D) :
    padBlock p b (P b) i j = if p i = b ∧ p j = b then gather p P i j else 0 := by
  obtain ⟨⟨s,u⟩,rfl⟩ := (number K p).symm.surjective i
  obtain ⟨⟨t,v⟩,rfl⟩ := (number K p).symm.surjective j
  change padBlock p b (P b) (coord K p s u) (coord K p t v) =
    if p (coord K p s u) = b ∧ p (coord K p t v) = b then
      gather p P (coord K p s u) (coord K p t v) else 0
  rw [label K p,label K p]
  by_cases same : s = t
  · subst t
    rw [padBlock,gather_entry,gather_entry]
    by_cases h : s = b
    · subst s; simp [selectBlock]
    · simp [selectBlock,h]
  · have no : ¬(s = b ∧ t = b) := fun h => same (h.1.trans h.2.symm)
    rw [ite_eq_right no]
    by_contra nz
    have h := gather_stays p (selectBlock p b (P b)) _ _ nz
    change p (coord K p s u) = p (coord K p t v) at h
    rw [label K p,label K p] at h
    exact same h

/-- An ambient frame of the padded sector has all its active rows on that
sector. Restricting to the actual sector coordinates preserves both inverse
identities, without choosing new coordinates or another inverse. -/
theorem padBlock_restrict (b : D) (P : Matrix (Slot K p b) (Slot K p b) K)
    [DecidableEq A] {U : Matrix D A K} {V : Matrix A D K}
    (uv : U * V = padBlock p b P) (vu : V * U = 1) :
    U.submatrix (coord K p b) id * V.submatrix id (coord K p b) = P ∧
      V.submatrix id (coord K p b) * U.submatrix (coord K p b) id = 1 := by
  have ufix : padBlock p b P * U = U := by rw [← uv,Matrix.mul_assoc,vu,Matrix.mul_one]
  have off (i : D) (hi : i ∉ Set.range (coord K p b)) (j : A) : U i j = 0 := by
    rw [← ufix,Matrix.mul_apply]
    exact Finset.sum_eq_zero (fun a _ => by rw [padBlock_zero_row p b P hi,zero_mul])
  constructor
  · ext i j
    change (U * V) (coord K p b i) (coord K p b j) = P i j
    rw [uv,padBlock_entry]
  · ext i j
    rw [← vu]
    change (∑ a, V i (coord K p b a) * U (coord K p b a) j) = ∑ a, V i a * U a j
    exact Fintype.sum_of_injective (coord K p b) (coord_injective p b)
      (fun a => V i (coord K p b a) * U (coord K p b a) j) (fun a => V i a * U a j)
      (fun a ha => by rw [off a ha,mul_zero]) (fun _ => rfl)

end Holant.Channel.Filtration.Fiber

namespace Holant.Channel.Filtration.Data
open Oracle Oracle.Chart Matrix
open scoped Classical

variable {X D : Type} [Fintype D] {enc : X → Word} {S : X → Data D}
  {w : ∀ x, (S x).C} {b : X → D}
  {P : ∀ x, Fiber.Array (S x).K ((S x).label (w x))}

/-- Project the actual computed ambient matrix to the requested sector
without enumerating a new local alphabet or choosing new labels. -/
theorem InputData.read_padded_sector (h : InputData enc S)
    (wire : Oracle.Book.Read enc (fun x => (S x).wires) w)
    (sector : Tests enc b)
    (matrix : MatRead enc (order S) (fun x => Fiber.gather ((S x).label (w x)) (P x))) :
    MatRead enc (order S) (fun x => Fiber.padBlock ((S x).label (w x)) (b x) (P x (b x))) := by
  intro i j
  let p (x : X) := (S x).label (w x)
  have name : Tests enc p := h.labels id w (.identity _) wire
  have valid : Tests enc (fun x => p x i = b x ∧ p x j = b x) :=
    ((name.map (· i)).eq sector).and ((name.map (· j)).eq sector)
  exact (Oracle.Index.Item.choose valid (matrix i j) h.ops.zero).cong
    (fun x => (Fiber.padBlock_masked (p x) (P x) (b x) i j).symm)

theorem InputData.read_sector_frames (h : InputData enc S)
    (wire : Oracle.Book.Read enc (fun x => (S x).wires) w)
    (sector : Tests enc b)
    (matrix : MatRead enc (order S) (fun x => Fiber.gather ((S x).label (w x)) (P x)))
    (idem : ∀ x, P x (b x) * P x (b x) = P x (b x)) :
    ∃ (size : X → Fin (Fintype.card D + 1))
      (U : ∀ x, Matrix D (Fin (size x).val × Unit) (S x).K)
      (V : ∀ x, Matrix (Fin (size x).val × Unit) D (S x).K),
      Tests enc size ∧
      (∀ j, MatRead (fun x : {x // size x = j} => enc x.val) ((order S).pull Subtype.val)
        (fun x => (U x.val).submatrix id (Equiv.cast (congrArg (fun j => Fin j.val × Unit) x.property.symm)))) ∧
      (∀ j, MatRead (fun x : {x // size x = j} => enc x.val) ((order S).pull Subtype.val)
        (fun x => (V x.val).submatrix (Equiv.cast (congrArg (fun j => Fin j.val × Unit) x.property.symm)) id)) ∧
      ∀ x, U x * V x = Fiber.padBlock ((S x).label (w x)) (b x) (P x (b x)) ∧ V x * U x = 1 := by
  have r := h.read_padded_sector (P := P) wire sector matrix
  obtain ⟨size,U,V,hsize,hU,hV,ok⟩ := idempotent_frame_read h.ops r
    (fun x => Fiber.padBlock_idempotent ((S x).label (w x)) (b x) (P x (b x)) (idem x))
  exact ⟨size,U,V,hsize,hU,hV,fun x => (ok x).2⟩

theorem block_projections_idempotent (d : Data D) (P : ∀ e, Fiber.Array d.K (d.label e))
    (projection : ∀ v i, Images.Range (Physical.localFlatten d.table v i)
      (if Physical.dual d.pin v i then (Fiber.gather (d.label (Physical.edge d.pin v i))
        (P (Physical.edge d.pin v i)))ᵀ
       else Fiber.gather (d.label (Physical.edge d.pin v i)) (P (Physical.edge d.pin v i)))) :
    ∀ e b, P e b * P e b = P e b := by
  intro e b
  let port := d.pin.symm (e,false)
  have hp := projection port.1 port.2
  have hid : d.pin ⟨port.1,port.2⟩ = (e,false) := d.pin.apply_symm_apply _
  have hs : Physical.dual d.pin port.1 port.2 = false := congrArg Prod.snd hid
  have he : Physical.edge d.pin port.1 port.2 = e := congrArg Prod.fst hid
  rw [hs,he] at hp
  have h : Fiber.gather (d.label e) (P e) * Fiber.gather (d.label e) (P e) =
      Fiber.gather (d.label e) (P e) := by
    simpa only [Bool.false_eq_true,ite_false] using hp.idem
  have he : Fiber.gather (d.label e) (fun b => P e b * P e b) = Fiber.gather (d.label e) (P e) := by
    rw [Fiber.gather_mul,h]
  exact congrFun (Fiber.gather_inj (d.label e) he) b

section Change
open Oracle.Chart.Weyl
variable (d : Data D) (q : d.C → D) {A B : d.C → Type}
  [∀ e, Fintype (A e)] [∀ e, Fintype (B e)]
  (U : ∀ e, Matrix (d.FibreSlot q e) (A e) d.K)
  (V : ∀ e, Matrix (A e) (d.FibreSlot q e) d.K)
  (W : ∀ e, Matrix (d.FibreSlot q e) (B e) d.K)
  (Z : ∀ e, Matrix (B e) (d.FibreSlot q e) d.K)

def sectorFrameChange (v : d.W) (i : d.I v) :
    Matrix (B (Physical.edge d.pin v i)) (A (Physical.edge d.pin v i)) d.K :=
  let e := Physical.edge d.pin v i
  if Physical.dual d.pin v i then (V e * W e)ᵀ else Z e * U e

/-- Use the same full sector projector in two frames, with one incidence
change at each end. This writes the typed chart from the numerical recovered
coefficients, using the inverse-transpose change at the opposite end. -/
theorem compressSector_frame_change
    (p : ∀ e, Matrix (d.FibreSlot q e) (d.FibreSlot q e) d.K)
    (uv : ∀ e, U e * V e = p e) (vu : ∀ e, V e * U e = 1)
    (wz : ∀ e, W e * Z e = p e) (zw : ∀ e, Z e * W e = 1) (v : d.W) :
    d.compressSector q W Z v =
      kron (d.sectorFrameChange q U V W Z v) *ᵥ d.compressSector q U V v := by
  classical
  have local_eq (i : d.I v) :
      d.writeFrame q W Z v i = d.sectorFrameChange q U V W Z v i * d.writeFrame q U V v i := by
    let e := Physical.edge d.pin v i
    have frame := paired_frame_compare (uv e) (vu e) (wz e) (zw e)
    unfold writeFrame sectorFrameChange
    by_cases side : Physical.dual d.pin v i = true
    · simp only [ite_eq_left side]
      rw [← Matrix.transpose_mul,frame.2.2.1]
    · simp only [ite_eq_right side]
      exact frame.2.2.2.symm
  unfold compressSector
  rw [Matrix.mulVec_mulVec,kron_mul]
  rw [← funext local_eq]

end Change
end Holant.Channel.Filtration.Data

namespace Holant.Quadratic.Mixed.WeylNetwork.Fibre.SectorWiring
open Matrix Channel.Filtration
open scoped Classical

variable {D : Type} [Fintype D] {d : Data D} {B : Fibre d.K} {A : d.C → Type}
  [∀ e, Fintype (A e)] (L : SectorWiring B A) (o : L.Oriented)
  (b : d.C → D) (P : ∀ e, Fiber.Array d.K (d.label e))
  (U : ∀ e, Matrix D (A e) d.K) (V : ∀ e, Matrix (A e) D d.K)

def scopedRead (e : d.C) : Matrix (d.FibreSlot b e) (A e) d.K :=
  (U e).submatrix (Fiber.coord d.K (d.label e) (b e)) id

def scopedWrite (e : d.C) : Matrix (A e) (d.FibreSlot b e) d.K :=
  (V e).submatrix id (Fiber.coord d.K (d.label e) (b e))

def recoveredFibre : Fibre d.K :=
  L.extract o (d.compressSector b (scopedRead b U) (scopedWrite b V))

theorem recovered_sectorValue (uv : ∀ e, U e * V e = Fiber.padBlock (d.label e) (b e) (P e (b e)))
    (vu : ∀ e, V e * U e = 1)
    (projection : ∀ v i, Oracle.Chart.Images.Range (Physical.localFlatten d.table v i)
      (if Physical.dual d.pin v i then (Fiber.gather (d.label (Physical.edge d.pin v i))
        (P (Physical.edge d.pin v i)))ᵀ
       else Fiber.gather (d.label (Physical.edge d.pin v i)) (P (Physical.edge d.pin v i)))) :
    d.sectorValue b = (L.recoveredFibre o b U V).value := by
  have frames (e : d.C) := Fiber.padBlock_restrict (d.label e) (b e) (P e (b e)) (uv e) (vu e)
  have support := d.support_of_flatten_projection b (scopedRead b U) (scopedWrite b V) P
    (fun e => (frames e).1.symm) projection
  exact L.extract_supported_sector o b (scopedRead b U) (scopedWrite b V)
    (fun e => (frames e).2) support

/-- If the recovered coefficients are already the stored typed local
factors, their solver evaluates the original physical sector. -/
theorem recovered_sectorValue_typed (uv : ∀ e, U e * V e = Fiber.padBlock (d.label e) (b e) (P e (b e)))
    (vu : ∀ e, V e * U e = 1)
    (projection : ∀ v i, Oracle.Chart.Images.Range (Physical.localFlatten d.table v i)
      (if Physical.dual d.pin v i then (Fiber.gather (d.label (Physical.edge d.pin v i))
        (P (Physical.edge d.pin v i)))ᵀ
       else Fiber.gather (d.label (Physical.edge d.pin v i)) (P (Physical.edge d.pin v i))))
    (tables : ∀ v z, d.compressSector b (scopedRead b U) (scopedWrite b V) (L.vertex v) z =
      L.vertexTable v z) : d.sectorValue b = B.value := by
  have frames (e : d.C) := Fiber.padBlock_restrict (d.label e) (b e) (P e (b e)) (uv e) (vu e)
  have support := d.support_of_flatten_projection b (scopedRead b U) (scopedWrite b V) P
    (fun e => (frames e).1.symm) projection
  exact L.sectorValue_eq_value b (scopedRead b U) (scopedWrite b V) (fun e => (frames e).2)
    _ tables (d.expand_compressSector b (scopedRead b U) (scopedWrite b V) (fun e => (frames e).2) support)

end Holant.Quadratic.Mixed.WeylNetwork.Fibre.SectorWiring

namespace Holant.Channel.Filtration.Data
open Quadratic.Mixed.WeylNetwork
open scoped Classical

variable {D : Type} [Fintype D] (d : Data D)

/-- Assemble the whole packed value from the solver's compatible sectors.
An omitted sector has a zero local table in its actual physical coordinates. -/
theorem value_of_optional_fibres (B : (d.C → D) → Option (Fibre d.K))
    (live : ∀ b F, B b = some F → d.sectorValue b = F.value)
    (empty : ∀ b, B b = none →
      ∃ v, ∀ y : Physical.Cell d.K d.pin d.label v (fun i => b (Physical.edge d.pin v i)),
        d.table v (Physical.word d.K d.pin d.label v (fun i => b (Physical.edge d.pin v i)) y) = 0) :
    d.value = ∑ b : d.C → D, (B b).elim 0 Fibre.value := by
  rw [d.value_eq_sum_sectors]
  refine Finset.sum_congr rfl fun b _ => ?_
  cases eq : B b with
  | none =>
    obtain ⟨v,hv⟩ := empty b eq
    exact d.sectorValue_zero_at b v hv
  | some F => exact live b F eq

end Holant.Channel.Filtration.Data
