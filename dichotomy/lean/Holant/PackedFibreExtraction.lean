import Holant.PackedSectorFibre

/-! An oriented incidence map forces each local factor coordinate to occur
exactly once. This permits building the solver's local tables by reindexing. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Quadratic.Mixed.WeylNetwork.Fibre
open Channel.Filtration Oracle Tour
open scoped Classical
attribute [local instance] portFinite portDecidable

variable {D : Type} {d : Data D} {B : Fibre d.K} {A : d.C → Type}

namespace SectorWiring

variable (L : SectorWiring B A)

/-- End matching is stronger than ownership of edges. It ensures that the
local fibre coordinates include all the factors on the appropriate end. -/
structure Oriented (L : SectorWiring B A) : Prop where
  reg : ∀ v j, (B.reg.p ⟨v,j⟩).2 = Physical.dual d.pin (L.vertex v) (L.regPort v j)
  pure : ∀ v j s, (B.ports (⟨v,j⟩,s)).2 = Physical.dual d.pin (L.vertex v) (L.purePort v j s)

private def keys {J : Type} (owner : J → d.C) (v : d.W) :=
  Σ i : d.I v, { j // owner j = Physical.edge d.pin v i }

private theorem key_bijective {W J : Type} {I : W → Type} (vertex : W ≃ d.W)
    (wiring : (Σ v, I v) ≃ J × Bool) (owner : J → d.C)
    (attach : ∀ v, I v → d.I (vertex v))
    (edge_eq : ∀ v i, owner (wiring ⟨v,i⟩).1 = Physical.edge d.pin (vertex v) (attach v i))
    (side_eq : ∀ v i, (wiring ⟨v,i⟩).2 = Physical.dual d.pin (vertex v) (attach v i))
    (v : W) : Function.Bijective (fun i : I v =>
      (⟨attach v i,⟨(wiring ⟨v,i⟩).1,edge_eq v i⟩⟩ : keys owner (vertex v))) := by
  constructor
  · intro i j h
    have h₁ := congrArg (fun x : keys owner (vertex v) => x.2.val) h
    have hi : attach v i = attach v j := congrArg Sigma.fst h
    have h₂ : (wiring ⟨v,i⟩).2 = (wiring ⟨v,j⟩).2 :=
      (side_eq v i).trans ((congrArg (Physical.dual d.pin (vertex v)) hi).trans (side_eq v j).symm)
    have he := wiring.injective (Prod.ext h₁ h₂)
    exact eq_of_heq (Sigma.mk.inj_iff.mp he).2
  · rintro ⟨i,j,hj⟩
    obtain ⟨⟨w,k⟩, hk⟩ := wiring.surjective (j,Physical.dual d.pin (vertex v) i)
    have h₁ : (wiring ⟨w,k⟩).1 = j := congrArg Prod.fst hk
    have h₂ : (wiring ⟨w,k⟩).2 = Physical.dual d.pin (vertex v) i := congrArg Prod.snd hk
    have eq : (⟨vertex w,attach w k⟩ : Σ v, d.I v) = ⟨vertex v,i⟩ := d.pin.injective
      (Prod.ext ((edge_eq w k).symm.trans ((congrArg owner h₁).trans hj))
        ((side_eq w k).symm.trans h₂))
    have hv : w = v := vertex.injective (congrArg Sigma.fst eq)
    subst w
    have hi : attach v k = i := eq_of_heq (Sigma.mk.inj_iff.mp eq).2
    cases hi
    exact ⟨k,congrArg (Sigma.mk (attach v k)) (Subtype.ext h₁)⟩

private def pairEnds : (Σ v, Fin (B.m v) × Bool) ≃ (Σ v, Fin (B.m v)) × Bool where
  toFun q := (⟨q.1,q.2.1⟩,q.2.2)
  invFun q := ⟨q.1.1,q.1.2,q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def regKey (o : L.Oriented) (v : Fin B.reg.v) :
    Fin (B.reg.r v) ≃ keys L.regOwner (L.vertex v) :=
  Equiv.ofBijective _ (key_bijective L.vertex (B.reg.p.trans (Equiv.sigmaEquivProd _ _))
    L.regOwner L.regPort L.reg_at o.reg v)

private def pureKey (o : L.Oriented) (v : Fin B.reg.v) :
    Fin (B.m v) × Bool ≃ keys L.pureOwner (L.vertex v) :=
  Equiv.ofBijective _ (key_bijective L.vertex (pairEnds.trans B.ports) L.pureOwner
    (fun v j => L.purePort v j.1 j.2) (fun v j => L.pure_at v j.1 j.2)
    (fun v j => o.pure v j.1 j.2) v)

private def pairAssignments {I : Type} (R P : I → Type) :
    (∀ j : I × Bool, if j.2 then P j.1 else R j.1) ≃ (∀ i, R i) × (∀ i, P i) where
  toFun z := (fun i => z (i,false),fun i => z (i,true))
  invFun z j := by cases j with | mk i b => cases b; exact z.1 i; exact z.2 i
  left_inv z := by funext j; obtain ⟨i,b⟩ := j; cases b <;> rfl
  right_inv _ := rfl

private def separatePorts {I : Type} {R P : I → Type} (F : ∀ i, R i → Type)
    (H : ∀ i, P i → Type) :
    (∀ i, (∀ j, F i j) × (∀ j, H i j)) ≃
      (∀ j : Σ i, R i, F j.1 j.2) × (∀ j : Σ i, P i, H j.1 j.2) where
  toFun z := (fun j => (z j.1).1 j.2,fun j => (z j.1).2 j.2)
  invFun z i := (fun j => z.1 ⟨i,j⟩,fun j => z.2 ⟨i,j⟩)
  left_inv _ := rfl
  right_inv _ := rfl

private def sideEquiv (v : Fin B.reg.v) (j : Fin (B.m v) × Bool) :
    Fin (B.w (B.ports (⟨v,j.1⟩,j.2)).1) ≃
    (if j.2 then B.H v j.1 else B.A v j.1) := by
  obtain ⟨j,s⟩ := j
  cases s <;> exact Equiv.refl _

/-- The actual per-vertex factor coordinates, indexed exactly as in `Fibre.data`. -/
def coordinates (o : L.Oriented) (v : Fin B.reg.v) :
    (∀ i : d.I (L.vertex v), A (Physical.edge d.pin (L.vertex v) i)) ≃ B.Key v :=
  (Equiv.piCongrRight (fun i => L.split (Physical.edge d.pin (L.vertex v) i))).trans <|
    (separatePorts
      (fun i (j : {j // L.regOwner j = Physical.edge d.pin (L.vertex v) i}) => B.reg.D j.val)
      (fun i (j : {j // L.pureOwner j = Physical.edge d.pin (L.vertex v) i}) => Fin (B.w j.val))).trans <|
      (Equiv.piCongrLeft' (fun j : keys L.regOwner (L.vertex v) => B.reg.D j.2.val) (L.regKey o v).symm).prodCongr <|
        (Equiv.piCongrLeft' (fun j : keys L.pureOwner (L.vertex v) => Fin (B.w j.2.val))
          (L.pureKey o v).symm).trans <|
            (Equiv.piCongrRight (sideEquiv v)).trans (pairAssignments (B.A v) (B.H v))

theorem coordinates_read (o : L.Oriented) (v : Fin B.reg.v)
    (z : ∀ i : d.I (L.vertex v), A (Physical.edge d.pin (L.vertex v) i)) :
    Rigid.Pieces.head (B.data v) (L.coordinates o v z) = L.vertexTable v z := by
  rfl

/-- Keep the recovered register projectors, incidence data, and dimensions,
and form the local tables directly from the physical active coefficients. -/
def extract (o : L.Oriented)
    (G : ∀ v, (∀ i : d.I v, A (Physical.edge d.pin v i)) → d.K) : Fibre d.K :=
  { B with data := fun v r x y => G (L.vertex v) ((L.coordinates o v).symm (r,x,y)) }

private def extractWiring (o : L.Oriented)
    (G : ∀ v, (∀ i : d.I v, A (Physical.edge d.pin v i)) → d.K) : SectorWiring (L.extract o G) A :=
  { vertex := L.vertex
    regOwner := L.regOwner
    pureOwner := L.pureOwner
    split := L.split
    regPort := L.regPort
    purePort := L.purePort
    reg_at := L.reg_at
    pure_at := L.pure_at }

theorem extract_value (o : L.Oriented) [∀ e, Fintype (A e)]
    (G : ∀ v, (∀ i : d.I v, A (Physical.edge d.pin v i)) → d.K) :
    (∑ z : ∀ e, A e, ∏ v, G v (fun i => z (Physical.edge d.pin v i))) = (L.extract o G).value := by
  apply (L.extractWiring o G).value_eq_contraction G
  intro v z
  change G (L.vertex v) z = G (L.vertex v) ((L.coordinates o v).symm (L.coordinates o v z))
  exact (congrArg (G (L.vertex v)) ((L.coordinates o v).symm_apply_apply z)).symm

theorem extract_sectorValue [Fintype D] (o : L.Oriented) [∀ e, Fintype (A e)] (b : d.C → D)
    (U : ∀ e, Matrix (d.FibreSlot b e) (A e) d.K)
    (V : ∀ e, Matrix (A e) (d.FibreSlot b e) d.K)
    (paired : ∀ e, V e * U e = 1)
    (G : ∀ v, (∀ i : d.I v, A (Physical.edge d.pin v i)) → d.K)
    (expand : ∀ v (x : ∀ i : d.I v, d.FibreSlot b (Physical.edge d.pin v i)),
      d.table v (fun i => Fiber.coord d.K (d.label (Physical.edge d.pin v i))
        (b (Physical.edge d.pin v i)) (x i)) =
      ∑ y, G v y * ∏ i, if Physical.dual d.pin v i then
        V (Physical.edge d.pin v i) (y i) (x i) else U (Physical.edge d.pin v i) (x i) (y i)) :
    d.sectorValue b = (L.extract o G).value :=
  (d.sectorValue_frames b U V paired G expand).trans (L.extract_value o G)

end SectorWiring
end Holant.Quadratic.Mixed.WeylNetwork.Fibre
