import Holant.MachineFibrePortPositions
import Holant.PackedPhysicalFibreWiring

/-! Solver keys read the digit of the actual formal end at each
registered or paired port, including both ends of a loop. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace Holant.Quadratic.Mixed.WeylNetwork.Fibre.SectorWiring
open Channel.Filtration Oracle.Tour
open scoped Classical
attribute [local instance] portFinite portDecidable

variable {D : Type} {d : Data D} {B : Fibre d.K} {A : d.C → Type}
  (L : SectorWiring B A) (o : L.Oriented)

def reindex {T : d.C → Type} (u : ∀ e,T e ≃ A e) : SectorWiring B T :=
  { L with split := fun e => (u e).trans (L.split e) }

include o in
theorem reindexOriented {T : d.C → Type} (u : ∀ e,T e ≃ A e) : (L.reindex u).Oriented :=
  ⟨o.reg,o.pure⟩

theorem coordinates_reindex {T : d.C → Type} (u : ∀ e,T e ≃ A e)
    (v : Fin B.reg.v) (z : ∀ i : d.I (L.vertex v),T (Physical.edge d.pin (L.vertex v) i)) :
    (L.reindex u).coordinates (L.reindexOriented o u) v z =
      L.coordinates o v (fun i => u _ (z i)) := by
  rfl

theorem coordinates_symm_reindex {T : d.C → Type} (u : ∀ e,T e ≃ A e)
    (v : Fin B.reg.v) (key : B.Key v) (i : d.I (L.vertex v)) :
    u _ (((L.reindex u).coordinates (L.reindexOriented o u) v).symm key i) =
      (L.coordinates o v).symm key i := by
  have eq := L.coordinates_reindex o u v (((L.reindex u).coordinates (L.reindexOriented o u) v).symm key)
  rw [Equiv.apply_symm_apply] at eq
  exact congrFun ((L.coordinates o v).injective
    (eq.symm.trans ((L.coordinates o v).apply_symm_apply key).symm)) i

theorem coordinates_register (v : Fin B.reg.v) (z : ∀ i : d.I (L.vertex v),
    A (Physical.edge d.pin (L.vertex v) i)) (j : Fin (B.reg.r v)) :
    (L.coordinates o v z).1 j =
      ((L.split (Physical.edge d.pin (L.vertex v) (L.regPort v j)))
        (z (L.regPort v j))).1 ⟨(B.reg.p ⟨v,j⟩).1,L.reg_at v j⟩ := by
  rfl

theorem coordinates_first (v : Fin B.reg.v) (z : ∀ i : d.I (L.vertex v),
    A (Physical.edge d.pin (L.vertex v) i)) (j : Fin (B.m v)) :
    (L.coordinates o v z).2.1 j =
      ((L.split (Physical.edge d.pin (L.vertex v) (L.purePort v j false)))
        (z (L.purePort v j false))).2 ⟨(B.ports (⟨v,j⟩,false)).1,L.pure_at v j false⟩ := by
  rfl

theorem coordinates_last (v : Fin B.reg.v) (z : ∀ i : d.I (L.vertex v),
    A (Physical.edge d.pin (L.vertex v) i)) (j : Fin (B.m v)) :
    (L.coordinates o v z).2.2 j =
      ((L.split (Physical.edge d.pin (L.vertex v) (L.purePort v j true)))
        (z (L.purePort v j true))).2 ⟨(B.ports (⟨v,j⟩,true)).1,L.pure_at v j true⟩ := by
  rfl

theorem coordinates_symm_register (v : Fin B.reg.v) (key : B.Key v) (j : Fin (B.reg.r v)) :
    key.1 j =
      ((L.split (Physical.edge d.pin (L.vertex v) (L.regPort v j)))
        ((L.coordinates o v).symm key (L.regPort v j))).1
          ⟨(B.reg.p ⟨v,j⟩).1,L.reg_at v j⟩ := by
  simpa only [Equiv.apply_symm_apply] using L.coordinates_register o v ((L.coordinates o v).symm key) j

theorem coordinates_symm_first (v : Fin B.reg.v) (key : B.Key v) (j : Fin (B.m v)) :
    key.2.1 j =
      ((L.split (Physical.edge d.pin (L.vertex v) (L.purePort v j false)))
        ((L.coordinates o v).symm key (L.purePort v j false))).2
          ⟨(B.ports (⟨v,j⟩,false)).1,L.pure_at v j false⟩ := by
  simpa only [Equiv.apply_symm_apply] using L.coordinates_first o v ((L.coordinates o v).symm key) j

theorem coordinates_symm_last (v : Fin B.reg.v) (key : B.Key v) (j : Fin (B.m v)) :
    key.2.2 j =
      ((L.split (Physical.edge d.pin (L.vertex v) (L.purePort v j true)))
        ((L.coordinates o v).symm key (L.purePort v j true))).2
          ⟨(B.ports (⟨v,j⟩,true)).1,L.pure_at v j true⟩ := by
  simpa only [Equiv.apply_symm_apply] using L.coordinates_last o v ((L.coordinates o v).symm key) j

end Holant.Quadratic.Mixed.WeylNetwork.Fibre.SectorWiring

namespace Holant.Channel.Filtration.Data.PhysicalLayout
open Oracle Oracle.Book
open scoped Classical

variable {D : Type} {s : Data D} {a : ℕ} (G : PhysicalLayout s a)

def registeredSlot (wire : s.C) (i : Fin G.regBook.entries.length) (owner : G.regOwner i = wire) :
    G.ActiveOn wire :=
  ⟨(G.regBook.order.symm i).val,Or.inl (G.regBook.order.symm i).property,owner⟩

def pureSlot (wire : s.C) (i : Fin G.pureBook.entries.length) (owner : G.pureOwner i = wire) :
    G.ActiveOn wire :=
  ⟨(G.pureBook.order.symm i).val,Or.inr (G.pureBook.order.symm i).property,owner⟩

theorem slotSplit_register (wire : s.C) (word : G.SlotWord wire)
    (i : Fin G.regBook.entries.length) (owner : G.regOwner i = wire) :
    (G.slotSplit wire word).1 ⟨i,owner⟩ = word (G.registeredSlot wire i owner) := by
  rfl

theorem slotSplit_pure (wire : s.C) (word : G.SlotWord wire)
    (i : Fin G.pureBook.entries.length) (owner : G.pureOwner i = wire) :
    (G.slotSplit wire word).2 ⟨i,owner⟩ = word (G.pureSlot wire i owner) := by
  rfl

end Holant.Channel.Filtration.Data.PhysicalLayout
