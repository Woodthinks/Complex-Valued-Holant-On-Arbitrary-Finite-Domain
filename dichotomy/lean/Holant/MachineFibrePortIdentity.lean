import Holant.MachineFibrePortJointWord

/-! A compact position found from a formal incidence leads back to
that exact input port. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Channel.Filtration.Data.PhysicalLayout
open Matrix Oracle Oracle.Book Oracle.Tour Physical Quadratic.Mixed.WeylNetwork
open scoped Classical

variable {D : Type} {s : Data D} {a : ℕ} (G : PhysicalLayout s a)
  {T : s.C → Type} (coord : ∀ c,T c ≃ G.SlotWord c)
  {labels : Fin G.regBook.entries.length → Type} [∀ i,Fintype (labels i)]
  (packet : ∀ i,labels i → Oracle.Chart.Relay.Label (Fin (G.regDegree i)) s.K)

local notation "W" => (G.sectorWiring packet coord)
local notation "ori" => (G.sectorWiring_oriented packet coord)

theorem registerPosition_port (v : Fin (vertexCount (d := s))) (i : s.I (vertex v)) (slot : Fin a)
    (retained : G.retained (formalPortEnd s (vertex v) i slot).1) :
    (W).regPort v (G.registerPosition v (formalPortEnd s (vertex v) i slot) retained
      (by simp [formalOwner,formalPortEnd_incidence])) = i := by
  let t := formalPortEnd s (vertex v) i slot
  let h : s.formalOwner t = vertex v := by simp [t,formalOwner,formalPortEnd_incidence]
  let j := G.registerPosition v t retained h
  have tip : (G.regTip v j).val = t := G.registerPosition_tip v t retained h
  have address : G.regAddress v j = (G.regBook.order ⟨t.1,retained⟩,t.2) := by
    unfold regAddress
    have second := congrArg Prod.snd tip
    exact Prod.ext (congrArg G.regBook.order (Subtype.ext (congrArg Prod.fst tip))) second
  have wire := (W).reg_at v j
  have side := (ori).reg v j
  change G.regOwner (G.regAddress v j).1 = edge s.pin (vertex v) ((W).regPort v j) at wire
  change (G.regAddress v j).2 = dual s.pin (vertex v) ((W).regPort v j) at side
  rw [address] at wire side
  have edgeEq : edge s.pin (vertex v) ((W).regPort v j) = edge s.pin (vertex v) i := by
    simpa [regOwner,registeredPlace,t,formalPortEnd,slotOnWire_place] using wire.symm
  have sideEq : dual s.pin (vertex v) ((W).regPort v j) = dual s.pin (vertex v) i := by
    simpa [t,formalPortEnd] using side.symm
  have pair : (⟨vertex v,(W).regPort v j⟩ : Σ v,s.I v) = ⟨vertex v,i⟩ :=
    s.pin.injective (Prod.ext edgeEq sideEq)
  exact eq_of_heq (Sigma.mk.inj_iff.mp pair).2

theorem purePosition_port (v : Fin (vertexCount (d := s))) (i : s.I (vertex v)) (slot : Fin a)
    (pure : G.pure (formalPortEnd s (vertex v) i slot).1) :
    let t := formalPortEnd s (vertex v) i slot
    let q := G.purePosition t pure
    q.1.1 = v ∧
      (⟨vertex q.1.1,(W).purePort q.1.1 q.1.2 q.2⟩ : Σ v,s.I v) = ⟨vertex v,i⟩ := by
  let t := formalPortEnd s (vertex v) i slot
  let q := G.purePosition t pure
  have owner : s.formalOwner t = vertex v := by simp [t,formalOwner,formalPortEnd_incidence]
  have same : q.1.1 = v := s.nodes.order.symm.injective
    ((G.purePosition_owner t pure).trans owner)
  refine ⟨same,?_⟩
  have address : G.pureAddress q.1.1 q.1.2 q.2 = G.pureEndAddress t pure := by
    exact G.pureWiring.apply_symm_apply (G.pureEndAddress t pure)
  have wire := (W).pure_at q.1.1 q.1.2 q.2
  have side := (ori).pure q.1.1 q.1.2 q.2
  change G.pureOwner (G.pureAddress q.1.1 q.1.2 q.2).1 =
    edge s.pin (vertex q.1.1) ((W).purePort q.1.1 q.1.2 q.2) at wire
  change (G.pureAddress q.1.1 q.1.2 q.2).2 =
    dual s.pin (vertex q.1.1) ((W).purePort q.1.1 q.1.2 q.2) at side
  rw [address] at wire side
  have edgeEq : edge s.pin (vertex q.1.1) ((W).purePort q.1.1 q.1.2 q.2) =
      edge s.pin (vertex v) i := by
    simpa [pureOwner,purePlace,pureEndAddress,t,formalPortEnd,slotOnWire_place] using wire.symm
  have sideEq : dual s.pin (vertex q.1.1) ((W).purePort q.1.1 q.1.2 q.2) =
      dual s.pin (vertex v) i := by
    simpa [pureEndAddress,t,formalPortEnd] using side.symm
  exact s.pin.injective (Prod.ext edgeEq sideEq)

end Holant.Channel.Filtration.Data.PhysicalLayout
