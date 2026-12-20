import Holant.MachineFibrePhysicalPackets
import Holant.PackedPhysicalFibreWiring

/-! The compact fibre has at most one formal slot per physical port
and slot number. Its local arity is therefore bounded by the input
arity times the fixed number of terminal slots. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Channel.Filtration.Data.PhysicalLayout
open Oracle Oracle.Book Oracle.Tour Quadratic.Mixed.WeylNetwork
open scoped Classical

variable {D : Type} {s : Data D} {a : ℕ} (G : PhysicalLayout s a)

private def localPort (v : s.W) (t : FormalEnd s a) (h : s.formalOwner t = v) : s.I v :=
  cast (congrArg s.I h) (s.formalIncidence t).2

private theorem localPort_sigma (v : s.W) (t : FormalEnd s a) (h : s.formalOwner t = v) :
    (⟨v,localPort v t h⟩ : Σ v,s.I v) = s.formalIncidence t := by
  unfold formalOwner at h
  cases h
  exact Sigma.eta _

private def localAddress (v : s.W) (t : {t : FormalEnd s a // s.formalOwner t = v}) :
    s.I v × Fin a := (localPort v t.val t.property,s.formalSlot t.val)

private theorem localAddress_injective (v : s.W) : Function.Injective (localAddress (s := s) (a := a) v) := by
  intro t u eq
  have port : localPort v t.val t.property = localPort v u.val u.property :=
    congrArg Prod.fst eq
  have slot := congrArg Prod.snd eq
  have incidence : s.formalIncidence t.val = s.formalIncidence u.val := by
    rw [← localPort_sigma v t.val t.property,← localPort_sigma v u.val u.property,port]
  have ends : (s.formalWire t.val,t.val.2) = (s.formalWire u.val,u.val.2) := by
    have h := congrArg s.pin incidence
    simpa only [formalIncidence,Equiv.apply_symm_apply] using h
  have wire := congrArg Prod.fst ends
  have side := congrArg Prod.snd ends
  have place : formalPlace s t.val.1 = formalPlace s u.val.1 := Prod.ext wire slot
  have number : t.val.1 = u.val.1 := (formalPlaceEquiv s a).injective place
  exact Subtype.ext (Prod.ext number side)

theorem regArity_le (v : Fin (vertexCount (d := s))) :
    G.regArity v ≤ Fintype.card (s.I (vertex v)) * a := by
  have bound : Fintype.card (G.RegisterAt (vertex v)) ≤
      Fintype.card (s.I (vertex v) × Fin a) :=
    Fintype.card_le_of_injective (fun t => localAddress (vertex v) ⟨t.val,t.property.2⟩)
      (fun _ _ h => by
        have eq := congrArg Subtype.val (localAddress_injective (vertex v) h)
        exact Subtype.ext eq)
  change (G.registerPorts (vertex v)).entries.length ≤ _
  rw [Book.length (fun _ : Unit => G.registerPorts (vertex v)) ()]
  simpa only [Fintype.card_prod,Fintype.card_fin] using bound

theorem pureArity_le (v : Fin (vertexCount (d := s))) :
    G.pureArity v ≤ Fintype.card (s.I (vertex v)) * a := by
  have bound : Fintype.card (G.PairAt (vertex v)) ≤
      Fintype.card (s.I (vertex v) × Fin a) :=
    Fintype.card_le_of_injective (fun t => localAddress (vertex v) ⟨t.val,t.property.2.2⟩)
      (fun _ _ h => by
        have eq := congrArg Subtype.val (localAddress_injective (vertex v) h)
        exact Subtype.ext eq)
  change (G.purePairs (vertex v)).entries.length ≤ _
  rw [Book.length (fun _ : Unit => G.purePairs (vertex v)) ()]
  simpa only [Fintype.card_prod,Fintype.card_fin] using bound

theorem skeleton_bounded {K : Type} [Field K]
    {labels : Fin G.regBook.entries.length → Type} [∀ i,Fintype (labels i)]
    (packet : ∀ i,labels i → Oracle.Chart.Relay.Label (Fin (G.regDegree i)) K)
    {d m : ℕ} (degree : ∀ i,G.degree i ≤ d) (arity : ∀ v,Fintype.card (s.I v) ≤ m) :
    (G.skeleton K labels packet).Bounded d (m * a) where
  width i := by
    change Fintype.card (Fin (G.degree (G.regBook.order.symm i).val)) ≤ d
    rw [Fintype.card_fin]
    exact degree _
  short v := (G.regArity_le v).trans (Nat.mul_le_mul_right a (arity (vertex v)))
  small i := degree (G.pureBook.order.symm i).val
  few v := (G.pureArity_le v).trans (Nat.mul_le_mul_right a (arity (vertex v)))

theorem jointFibre_bounded
    {labels : Fin G.regBook.entries.length → Type} [∀ i,Fintype (labels i)]
    (packet : ∀ i,labels i → Oracle.Chart.Relay.Label (Fin (G.regDegree i)) s.K)
    {A : s.C → Type} (word : ∀ wire,A wire ≃ G.SlotWord wire)
    (coefficient : ∀ v,(∀ i : s.I v,A (Physical.edge s.pin v i)) → s.K)
    {d m : ℕ} (degree : ∀ i,G.degree i ≤ d) (arity : ∀ v,Fintype.card (s.I v) ≤ m) :
    (G.jointFibre packet word coefficient).Bounded d (m * a) := by
  have h := G.skeleton_bounded packet degree arity
  exact ⟨h.width,h.short,h.small,h.few⟩

end Holant.Channel.Filtration.Data.PhysicalLayout
