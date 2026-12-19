import Holant.MachineRegisterChains
import Holant.MachineRegisterDecoder

/-! Producing one block of a separated contraction, with explicit
access to its registers, wire bases and cycles. A naming of the
lines can be chosen later, identically across compatible fibres. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace Holant.Quadratic.Mixed.WeylNetwork.Fibre
open Oracle Tour ClassicalSum.Cycle Channel.Filtration.Rigid
attribute [local instance] portFinite portDecidable
variable {X Y : Type} {enc : X → Word} {code : Y → Word} {K : X → Type}
  [∀ x, Field (K x)] {e : Index K} {R : ∀ x, Fibre (K x)} {d w : ℕ}


open Oracle.Chart Oracle.Chart.Weyl ClassicalSum

structure Placed {K L Ω : Type} [Field K] [Field L] [Field Ω]
    [Algebra K L] [Algebra K Ω] {p : ℕ} [CharP L p]
    {d w : ℕ} {B : Fibre K} (c : B.Valid d w Ω) (θ : L →ₐ[K] Ω) (hp : d < p) where
  z : B.Marks
  hz : B.valid z
  dual : ∀ i, State B.reg.p B.reg.D i → K
  valid : Source.Valid { B.load z with g := dual } d w Ω
  chart : ∀ i, Table d (B.reg.D i) L
  fit : ∀ i, (chart i).Fits (B.reg.change (algebraMap K L) i)

namespace Placed
variable {K L Ω : Type} [Field K] [Field L] [Field Ω] [Algebra K L] [Algebra K Ω]
  {p : ℕ} [CharP L p] {B : Fibre K} {c : B.Valid d w Ω} {θ : L →ₐ[K] Ω}
  {hp : d < p} (P : Placed c θ hp)

abbrev src := { B.load P.z with g := P.dual }
def A := P.src.equip θ hp P.valid P.chart P.fit
def ws := (B.circle.walks (B.matrices P.z) d).map (Walk.change (algebraMap K L))

def block {J : Type} {b : ℕ} (N : P.A.register.Naming J d b) :=
  P.A.register.block N 1 one_ne_zero P.ws

theorem result {J : Type} {b : ℕ} (N : P.A.register.Naming J d b) :
    Block.contraction (some (P.block N)) = algebraMap K L B.value := by
  rw [block,Register.block_scalar,one_mul,ws,Walk.change_all,
    walk_result c.product P.hz c.small,map_mul]
  exact congrArg (· * (algebraMap K L) (Walk.product (B.circle.walks (B.matrices P.z) d)))
    (P.src.equip_value θ hp P.valid P.chart P.fit)

end Placed
variable {L Ω : X → Type} [∀ x, Field (Ω x)] [∀ x, Algebra (K x) (Ω x)]
  [∀ x, Field (L x)] [∀ x, Algebra (K x) (L x)]
  {p : X → ℕ} [∀ x, CharP (L x) (p x)] {c : ∀ x, (R x).Valid d w (Ω x)}
  {θ : ∀ x, L x →ₐ[K x] Ω x} {hp : ∀ x, d < p x} {f : Index L}

structure Generated (enc : X → Word) (f : Index L)
    (P : ∀ x, Placed (c x) (θ x) (hp x)) : Prop where
  frame : Source.Built enc f (fun x => (P x).src) d w (fun x => (P x).A)
  cycles : Walks enc f (fun x => (P x).ws)

theorem Access.generate [∀ x, Fintype (L x)] {n : ℕ} (h : Access enc e R)
    (c : ∀ x, (R x).Valid d w (Ω x)) (obs : Source.Observed enc e (fun x => (R x).reg))
    (bound : Adequate d K Ω n) (g : Extension.Indexed enc e f)
    (hd : ∀ x, n ∣ Module.finrank (K x) (L x)) (hp : ∀ x, d < p x)
    (θ : ∀ x, L x →ₐ[K x] Ω x) :
    ∃ P : ∀ x, Placed (c x) (θ x) (hp x), Generated enc f P := by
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
  refine ⟨P,⟨tables,tables.program q.wires q.gates (fun x => (c x).short) q.arity q.endAt ?_ ?_,?_⟩,
    (((h.pure a g.ground).pad g.ground (d := fun _ => d) (.const _ d)).walks.extension g)⟩
  · intro Y code t i ht hi
    exact g.embed t _ ht (q.scalar t i ht hi)
  · intro Y code t i y ht hi hy
    exact g.embed t _ ht (q.ket t i y ht hi hy)
  exact fun x => (S x).equip_value (θ x) (hp x) (hv x) _ _

theorem Generated.data {P : ∀ x, Placed (c x) (θ x) (hp x)}
    (h : Generated enc f P) (ops : f.RingOps false (fun _ => True) enc)
    {J : X → Type} {b : ℕ} {name : ∀ x, J x → Word}
    (N : ∀ x, (P x).A.register.Naming (J x) d b)
    (labels : ∀ {Y : Type} {code : Y → Word} (t : Y → X) (l : ∀ y, J (t y)),
      Computes code (fun y => enc (t y)) → Tape code (fun y => name (t y)) l →
      Register.Decode code (f.pull t) (fun y => (P (t y)).A.register)
        (fun y => (P (t y)).A.letters) (fun y => N (t y)) l) :
    BlockData enc name f (fun x => (P x).block (N x)) :=
  h.frame.program.blockData N ops (v := fun _ => 1) (fun _ => one_ne_zero)
    ops.one h.cycles labels

end Holant.Quadratic.Mixed.WeylNetwork.Fibre
