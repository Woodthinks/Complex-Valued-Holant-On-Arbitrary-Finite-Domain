import Holant.ClassicalPacketNormalized

/-! Residues of the physical packet ratio with an arbitrary row guard.
The same order is used for each numerator and identity measurement. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section

namespace Holant.Many.Local
open Matrix Channel Pauli Pauli.Conditional Pauli.Display Pauli.Change Pauli.Assembly Cook.Directed
  ClassicalSum
open scoped Classical Kronecker
attribute [local instance] tupleSort Family.tupleEq Catalog.occupiedTuple

variable {C D W E T σ F K : Type} {I : W → Type} [Fintype E] [DecidableEq E]
  [Fintype W] [DecidableEq W] [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  [Fintype F] [DecidableEq F] {L : σ → Type} [∀ u,Fintype (L u)] [Field K]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  (pin : (Σ v,I v) ≃ E × Bool) (P : E → Placement C D D) (Q : ∀ v,I v → Placement C D D)
  (f : ∀ v,(I v → D) → ℂ)
  (H : Pauli.Physical S) (tied : Tied pin P Q) (available : ∀ v,Available (Q v) S (f v))
  (A : Catalog S L) (s : F → σ)

def packetRatio (B : T → E → Channel.Op (D × D)) (R : E → Channel.Op D) (ts : List T) : ℂ :=
  packetTrace pin f B ts / packetTrace pin f (fun _ e => Route.line (pack (R e))) ts

include tied available in
theorem packetRatio_residue
    {J : E → Type} [∀ e,Fintype (J e)] [∀ e,DecidableEq (J e)]
    (R : ∀ e,J e → Channel.Op D)
    (base : ∀ e,Code S (P e) (R e)) (block : Tuple L s → ∀ e,J e)
    (blocks : ∀ e,Reads S (A.place s) (A.sectors s) (P e) (R e) (fun x => block x e))
    {Z : T → E → Type} [∀ t e,Fintype (Z t e)]
    (B : ∀ t e,Z t e → Channel.Op (D × D))
    (code : ∀ t e,Code S (Pauli.Physical.matrices (P e)) (B t e))
    (choice : Tuple L s → ∀ t e,Z t e)
    (read : ∀ t e,Reads S (A.place s) (A.sectors s)
      (Pauli.Physical.matrices (P e)) (B t e) (fun x => choice x t e))
    (ts : List T) (ν : Descent.Place K)
    (guard : Tuple L s → Prop) [DecidablePred guard]
    (guarded : (A.family H).withPins.family.has s (fun x => if guard x then 1 else 0))
    (value : Tuple L s → K) (zero : ∀ x,¬ guard x → value x = 0)
    (live : ∀ x,guard x → ∃ u : ν.A,
      ν.A.subtype u = packetRatio pin f (fun t e => B t e (choice x t e))
        (fun e => R e (block x e)) ts ∧ ν.reduce u = value x) :
    (A.family H).withPins.family.residue ν.A.subtype ν.reduce s value := by
  let numerator (x : Tuple L s) := packetTrace pin f (fun t e => B t e (choice x t e)) ts
  let denominator (x : Tuple L s) := packetTrace pin f
    (fun _ e => Code.matrixIdentity (E := R e) (block x e)) ts
  have density := wireDensity_available pin P Q f H tied available
  have first : (A.family H).has s numerator :=
    A.packet_product_trace P s H B code choice read (wireDensity pin f) density ts
  have ident (e : E) : Reads S (A.place s) (A.sectors s) (Pauli.Physical.matrices (P e))
      (Code.matrixIdentity (E := R e)) (fun x => block x e) :=
    Reads.control H (base e) (blocks e) ((base e).reads_matrixIdentity H)
  have second : (A.family H).has s denominator :=
    A.packet_product_trace P s H (Z := fun _ => J)
      (fun _ e => Code.matrixIdentity (E := R e)) (fun _ e => (base e).matrixIdentity_code H)
      (fun x _ e => block x e) (fun _ e => ident e) (wireDensity pin f) density ts
  exact (A.family H).withPins.family.residue_guarded_ratio ν guard numerator denominator value guarded
    ((A.family H).has_in_withPins first) ((A.family H).has_in_withPins second) zero live

end Holant.Many.Local
