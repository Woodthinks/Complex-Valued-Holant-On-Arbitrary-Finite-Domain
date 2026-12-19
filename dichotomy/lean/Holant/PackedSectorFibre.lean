import Holant.PackedSectorFrame
import Holant.MachineRegisterFibre

/-! Attach the two families of wires of a residue fibre to the physical
edges, and read its local tables in the physical active coordinates. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Quadratic.Mixed.WeylNetwork.Fibre
open Channel.Filtration Oracle Tour
open scoped Classical
attribute [local instance] portFinite portDecidable

variable {D : Type} [Fintype D] {d : Data D} (B : Fibre d.K)
  (A : d.C → Type)

/-- Each register coordinate and pure coordinate is owned by one physical
edge. The port maps locate the occurrences at the original vertex. -/
structure SectorWiring where
  vertex : Fin B.reg.v ≃ d.W
  regOwner : Fin B.reg.n → d.C
  pureOwner : Fin B.n → d.C
  split : ∀ e, A e ≃
    (∀ j : {i // regOwner i = e}, B.reg.D j.val) ×
    (∀ j : {i // pureOwner i = e}, Fin (B.w j.val))
  regPort : ∀ v, Fin (B.reg.r v) → d.I (vertex v)
  purePort : ∀ v, Fin (B.m v) → Bool → d.I (vertex v)
  reg_at : ∀ v j, regOwner (B.reg.p ⟨v,j⟩).1 = Physical.edge d.pin (vertex v) (regPort v j)
  pure_at : ∀ v j s, pureOwner (B.ports (⟨v,j⟩,s)).1 =
    Physical.edge d.pin (vertex v) (purePort v j s)

namespace SectorWiring

variable {B A} (L : SectorWiring B A)

private def collect {E J : Type} (owner : J → E) (S : J → Type) :
    (∀ e, ∀ j : {i // owner i = e}, S j.val) ≃ (∀ j, S j) where
  toFun z j := z (owner j) ⟨j,rfl⟩
  invFun z _ j := z j.val
  left_inv z := by
    funext e j
    obtain ⟨j,h⟩ := j
    subst e
    rfl
  right_inv _ := rfl

private def distribute {E : Type} (S T : E → Type) :
    (∀ e, S e × T e) ≃ (∀ e, S e) × (∀ e, T e) where
  toFun z := (fun e => (z e).1, fun e => (z e).2)
  invFun z e := (z.1 e,z.2 e)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Reindex a physical active assignment as two independent wire assignments. -/
def assignment : (∀ e, A e) ≃ (∀ j, B.reg.D j) × (∀ j, Fin (B.w j)) :=
  (Equiv.piCongrRight L.split).trans <|
    (distribute _ _).trans <|
      (collect L.regOwner B.reg.D).prodCongr (collect L.pureOwner (fun j => Fin (B.w j)))

omit [Fintype D] in
private theorem read_reg (z : ∀ e, A e) (e : d.C) (j : Fin B.reg.n) (h : L.regOwner j = e) :
    (L.split e (z e)).1 ⟨j,h⟩ = (L.assignment z).1 j := by
  subst e
  rfl

omit [Fintype D] in
private theorem read_pure (z : ∀ e, A e) (e : d.C) (j : Fin B.n) (h : L.pureOwner j = e) :
    (L.split e (z e)).2 ⟨j,h⟩ = (L.assignment z).2 j := by
  subst e
  rfl

/-- The three arguments of a fibre table are read from the active physical
coordinates at each registered port and each end of a pure pair. -/
def vertexTable (v : Fin B.reg.v) (z : ∀ i : d.I (L.vertex v), A (Physical.edge d.pin (L.vertex v) i)) :
    d.K :=
  B.data v
    (fun j => (L.split _ (z (L.regPort v j))).1 ⟨(B.reg.p ⟨v,j⟩).1,L.reg_at v j⟩)
    (fun j => (L.split _ (z (L.purePort v j false))).2 ⟨(B.ports (⟨v,j⟩,false)).1,L.pure_at v j false⟩)
    (fun j => (L.split _ (z (L.purePort v j true))).2 ⟨(B.ports (⟨v,j⟩,true)).1,L.pure_at v j true⟩)

omit [Fintype D] in
theorem value_eq_contraction [∀ e, Fintype (A e)]
    (G : ∀ v, (∀ i : d.I v, A (Physical.edge d.pin v i)) → d.K)
    (local_eq : ∀ v z, G (L.vertex v) z = L.vertexTable v z) :
    (∑ z : ∀ e, A e, ∏ v, G v (fun i => z (Physical.edge d.pin v i))) = B.value := by
  let term (p : (∀ j, B.reg.D j) × (∀ j, Fin (B.w j))) :=
    ∏ v, B.data v (read B.reg.p p.1 v)
      (fun j => B.circle.input p.2 ⟨v,j⟩) (fun j => B.circle.output p.2 ⟨v,j⟩)
  change _ = ∑ x, ∑ y, term (x,y)
  rw [← Fintype.sum_prod_type term]
  apply Fintype.sum_equiv L.assignment
  intro z
  symm
  apply Fintype.prod_equiv L.vertex
  intro v
  simp only [local_eq,vertexTable,read_reg,read_pure]
  rfl

/-- A sector expanded in paired rectangular frames equals the solver's
fibre contraction once the local tables are read at these physical ports. -/
theorem sectorValue_eq_value [∀ e, Fintype (A e)] (b : d.C → D)
    (U : ∀ e, Matrix (d.FibreSlot b e) (A e) d.K)
    (V : ∀ e, Matrix (A e) (d.FibreSlot b e) d.K)
    (paired : ∀ e, V e * U e = 1)
    (G : ∀ v, (∀ i : d.I v, A (Physical.edge d.pin v i)) → d.K)
    (local_eq : ∀ v z, G (L.vertex v) z = L.vertexTable v z)
    (expand : ∀ v (x : ∀ i : d.I v, d.FibreSlot b (Physical.edge d.pin v i)),
      d.table v (fun i => Fiber.coord d.K (d.label (Physical.edge d.pin v i))
        (b (Physical.edge d.pin v i)) (x i)) =
      ∑ y, G v y * ∏ i, if Physical.dual d.pin v i then
        V (Physical.edge d.pin v i) (y i) (x i) else U (Physical.edge d.pin v i) (x i) (y i)) :
    d.sectorValue b = B.value :=
  (d.sectorValue_frames b U V paired G expand).trans (L.value_eq_contraction G local_eq)

end SectorWiring
end Holant.Quadratic.Mixed.WeylNetwork.Fibre
