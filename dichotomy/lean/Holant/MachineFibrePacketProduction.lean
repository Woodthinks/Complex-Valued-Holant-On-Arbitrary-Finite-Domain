import Holant.MachineFibrePacketMatching
import Holant.MachineTerminalBlockProduction

/-! Retain the character table cardinality bound from the physical wire
search. This supplies the bijection with the input packet indices needed
both to decode a line and to read its value. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace Holant.Quadratic.Mixed.WeylNetwork.Fibre
open Oracle Tour ClassicalSum.Cycle Channel.Filtration.Rigid
attribute [local instance] portFinite portDecidable
variable {X : Type} {enc : X → Word} {K : X → Type}
  [∀ x, Field (K x)] {e : Index K} {R : ∀ x, Fibre (K x)} {d w : ℕ}
open Oracle.Chart Oracle.Chart.Weyl ClassicalSum

variable {L Ω : X → Type} [∀ x, Field (Ω x)] [∀ x, Algebra (K x) (Ω x)]
  [∀ x, Field (L x)] [∀ x, Algebra (K x) (L x)]
  {p : X → ℕ} [∀ x, CharP (L x) (p x)] {f : Index L}

theorem Access.generatePackets [∀ x, Fintype (L x)] {n : ℕ} (h : Access enc e R)
    (c : ∀ x, (R x).Valid d w (Ω x)) (obs : Source.Observed enc e (fun x => (R x).reg))
    (bound : Adequate d K Ω n) (g : Extension.Indexed enc e f)
    (hd : ∀ x, n ∣ Module.finrank (K x) (L x)) (hp : ∀ x, d < p x)
    (θ : ∀ x, L x →ₐ[K x] Ω x) :
    ∃ P : ∀ x, Placed (c x) (θ x) (hp x), Generated enc f P ∧ ∀ x,(P x).SmallDual := by
  obtain ⟨z,a,hz⟩ := h.marks (fun x => (c x).toBounded) g.ground (fun x => (c x).active)
  have q := h.load a
  choose v hv using fun x => ((c x).tests _ (hz x)).fill
  let S := fun x => { (R x).load (z x) with g := v x }
  have s : Source.Access enc e S := ⟨q.wires,q.gates,q.width,q.arity,q.endAt,q.scalar,q.ket⟩
  obtain ⟨u,hu,fit⟩ := s.choose hv obs bound g hd hp
  let P : ∀ x, Placed (c x) (θ x) (hp x) := fun x =>
    ⟨z x,hz x,v x,hv x,fun i => u ⟨x,i⟩,fun i => (fit ⟨x,i⟩).2⟩
  have tables : Setup.Tables enc f (fun x => (P x).A) := by
    intro Y code t i ht hi
    exact hu.read (fun y => ⟨t y,i y⟩) ((Source.wireIndex S).call (a := t) (v := i) ht hi)
  refine ⟨P,⟨⟨tables,tables.program q.wires q.gates (fun x => (c x).short) q.arity q.endAt ?_ ?_,?_⟩,
    (((h.pure a g.ground).pad g.ground (d := fun _ => d) (.const _ d)).walks.extension g)⟩,fun x i => (fit ⟨x,i⟩).1⟩
  · intro Y code t i ht hi
    exact g.embed t _ ht (q.scalar t i ht hi)
  · intro Y code t i y ht hi hy
    exact g.embed t _ ht (q.ket t i y ht hi hy)
  exact fun x => (S x).equip_value (θ x) (hp x) (hv x) _ _

end Holant.Quadratic.Mixed.WeylNetwork.Fibre

namespace Holant.Oracle.Blocks
open ClassicalSum Quadratic.Mixed.WeylNetwork Chart Chart.Weyl
open scoped Classical
attribute [local instance] tupleSort Holant.ClassicalSum.Family.tupleEq

variable {X : Type} {enc : X → Word} {σ : X → Type} {D : ∀ x, σ x → Type}
  [∀ x i,Fintype (D x i)] [∀ x i,DecidableEq (D x i)]
  {U : ∀ x,Sorted (D x)} {K L Ω : X → Type}
  [∀ x,Field (K x)] [∀ x,Field (L x)] [∀ x,Field (Ω x)] [∀ x,Fintype (L x)]
  [∀ x,Algebra (K x) (L x)] [∀ x,Algebra (K x) (Ω x)]
  {e : Index K} {f : Index L} {p : X → ℕ} [∀ x,CharP (L x) (p x)] {d w n : ℕ}
  {R : ∀ q : Query U,Fibre (K q.1)}

variable (bounds : ∀ q,(R q).Bounded d w)
  (packets : ∀ a : Active U (occupied R),∀ i,Source.EdgeCertificate (R a.val).reg (Ω a.val.1) i)
  (tiles : ∀ a : Active U (occupied R),∀ v,Fibre.TerminalComparison (R a.val) (Ω a.val.1) v)

/-- Produce one solver and one physical packet permutation per occupied
choice. No permutation, chart, or supporting witness is used on a void
choice. -/
theorem generateTerminalPackets
    (access : Fibre.Access (queryCode U enc) (e.pull Sigma.fst) R)
    (observed : Source.Observed (activeCode U (occupied R) enc) (e.pull (origin U (occupied R)))
      (fun a => (R a.val).reg))
    (adequate : Adequate d K Ω n) (extension : Extension.Indexed enc e f)
    (degree : ∀ x,n ∣ Module.finrank (K x) (L x)) (large : ∀ x,d < p x)
    (θ : ∀ x,L x →ₐ[K x] Ω x) :
    ∃ P : ∀ a : Active U (occupied R), Fibre.Placed (terminalValid bounds packets tiles a) (θ a.val.1) (large a.val.1),
      Fibre.Generated (activeCode U (occupied R) enc) (f.pull (origin U (occupied R))) P ∧
      Tests (queryCode U enc) (occupied R) ∧ Nonempty (∀ i,(P i).PacketNames) := by
  let η := origin U (occupied R)
  have toBase : Computes (activeCode U (occupied R) enc) (fun a => enc (η a)) := .first _ _
  have toQuery : Computes (queryCode U enc) (fun q => enc q.1) := .first _ _
  have all := access.active bounds (extension.ground.read Sigma.fst toQuery)
  have live : Fibre.Access (activeCode U (occupied R) enc) (e.pull η) (fun a => R a.val) :=
    access.read Subtype.val (.identity _)
  obtain ⟨P,data,small⟩ := live.generatePackets (terminalValid bounds packets tiles) observed
    (adequate.read η) (extension.read η toBase) (fun a => degree (η a)) (fun a => large (η a))
    (fun a => θ (η a))
  exact ⟨P,data,all,⟨fun i => Classical.choice ((P i).packetNames (small i))⟩⟩

end Holant.Oracle.Blocks
