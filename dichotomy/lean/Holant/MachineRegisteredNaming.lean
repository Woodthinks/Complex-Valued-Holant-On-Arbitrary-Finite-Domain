import Holant.MachineRegisteredLocalValues
import Holant.MachineRegisterDecoder
import Holant.MachineWiringPhysical

/-! A numerical line alphabet can carry the register labels through
any injective coding. Invalid words are decoded as absent. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Quadratic.Mixed.WeylNetwork.Register
open ClassicalSum
open scoped Classical

variable {K L : Type} [Field K] {d b : ℕ} (R : Register K)

def namingOfEmbedding (encode : Label R.G R.B ↪ L)
    (hd : ∀ e,Fintype.card (R.G e) ≤ d)
    (hb : ∀ v,Fintype.card (State R.p R.G v) ≤ b) : R.Naming L d b where
  encode := encode
  decode l := if h : l ∈ Set.range encode then some (Classical.choose h) else none
  inverse l z := by
    by_cases h : l ∈ Set.range encode
    · have hz : encode (Classical.choose h) = l := Classical.choose_spec h
      rw [dite_eq_left h,Option.some.injEq]
      constructor
      · intro e
        exact hz.symm.trans (congrArg encode e)
      · intro e
        exact encode.injective (hz.trans e)
    · rw [dite_eq_right h]
      constructor
      · simp
      · intro e
        exact (h ⟨z,e.symm⟩).elim
  letters e := List.ofFn (Fintype.equivFin (R.G e)).symm
  views v := List.ofFn (Fintype.equivFin (State R.p R.G v)).symm
  full e z := List.mem_ofFn.mpr ⟨Fintype.equivFin (R.G e) z,Equiv.symm_apply_apply _ _⟩
  cover v z := List.mem_ofFn.mpr ⟨Fintype.equivFin (State R.p R.G v) z,Equiv.symm_apply_apply _ _⟩
  hd := hd
  hb := hb

theorem namingOfEmbedding_decode {encode : Label R.G R.B ↪ L}
    {hd : ∀ e,Fintype.card (R.G e) ≤ d}
    {hb : ∀ v,Fintype.card (State R.p R.G v) ≤ b} (l : L) :
    ((R.namingOfEmbedding encode hd hb).decode l).isSome = true ↔ l ∈ Set.range encode := by
  change (if h : l ∈ Set.range encode then some (Classical.choose h) else none).isSome = true ↔
    l ∈ Set.range encode
  split
  · rename_i h
    exact ⟨fun _ => h,fun _ => rfl⟩
  · rename_i h
    exact ⟨fun h' => by contradiction,fun h' => (h h').elim⟩

end Holant.Quadratic.Mixed.WeylNetwork.Register

namespace Holant.Quadratic.Mixed.WeylNetwork.Register
open ClassicalSum
open scoped Classical

variable {K L : Type} [Field K] [DecidableEq K] {d b : ℕ} (R : Register K)
  (N : R.Naming L d b)

/-- Transfer the line support from decoded packet indices to all
physical words, including words outside the packet encoding. -/
theorem line_support_of_decoding (support : L → Prop)
    (encoded : ∀ z,(R.assemble N).line (N.encode z) ≠ 0 ↔ support (N.encode z))
    (valid : ∀ l,support l → ∃ z,l = N.encode z) :
    ∀ l,(R.assemble N).line l ≠ 0 ↔ support l := by
  intro l
  cases h : N.decode l with
  | none =>
    have zero : (R.assemble N).line l = 0 := by
      simp [Frame.line,assemble,h]
    have absent : ¬support l := by
      rintro hl
      obtain ⟨z,rfl⟩ := valid l hl
      have e := (N.inverse (N.encode z) z).mpr rfl
      rw [e] at h
      contradiction
    simp [zero,absent]
  | some z =>
    have eq := (N.inverse l z).mp h
    rw [eq]
    exact encoded z

end Holant.Quadratic.Mixed.WeylNetwork.Register

namespace Holant.Oracle.Chart.Weyl
open Matrix
open scoped Classical

variable {D I K : Type} [Fintype D] [Field K]
  (Q : I → Matrix (D × D) (D × D) K) (A : I → Matrix D D K)

/-- The packet index of a nonzero line is determined by the existing
projector action. This is the equality tested by the numeric decoder. -/
theorem packet_index_iff (orth : ∀ i j,i ≠ j → Q i * Q j = 0)
    (fixed : ∀ i,Q i *ᵥ flat (A i) = flat (A i))
    {j : I} {T : Matrix D D K} {c : K} (live : T ≠ 0)
    (eq : T = c • A j) (i : I) :
    Q i *ᵥ flat T = flat T ↔ i = j := by
  have target : Q j *ᵥ flat T = flat T := by
    rw [eq]
    change Q j *ᵥ (c • flat (A j)) = c • flat (A j)
    rw [Matrix.mulVec_smul,fixed]
  constructor
  · intro h
    by_contra ne
    have vanishes := congrArg (fun z => Q i *ᵥ z) target
    change Q i *ᵥ (Q j *ᵥ flat T) = Q i *ᵥ flat T at vanishes
    rw [Matrix.mulVec_mulVec,orth i j ne,Matrix.zero_mulVec,h] at vanishes
    exact live (Matrix.ext fun a b => congrFun vanishes (a,b) |>.symm)
  · rintro rfl
    exact target

variable {X : Type} {enc : X → Word} {F : X → Type} [∀ x,Field (F x)]
  {e : Index F} {P : ∀ x,Matrix (D × D) (D × D) (F x)} {T : ∀ x,Matrix D D (F x)}

/-- Membership of one candidate line in a numerical packet is decidable
from the recorded projector and chart matrices. -/
theorem packet_fixed_test (ops : e.RingOps false (fun _ => True) enc)
    (projection : MatRead enc e P) (matrix : MatRead enc e T) :
    Tests enc (fun x => P x *ᵥ flat (T x) = flat (T x)) := by
  let vector (x : X) : Matrix (D × D) Unit (F x) := fun i _ => flat (T x) i
  have read : MatRead enc e vector := fun i _ => matrix i.1 i.2
  have eq := (MatRead.mul ops projection read).eq read
  exact eq.iff fun x => by
    constructor
    · intro h
      funext i
      exact congrArg (fun A : Matrix (D × D) Unit (F x) => A i ()) h
    · intro h
      exact Matrix.ext fun i _ => congrFun h i

end Holant.Oracle.Chart.Weyl



namespace Holant.Oracle.Book
open scoped Classical

variable {I J : Type} {A : I → Type} {B : J → Type}
  (place : I ↪ J) (letter : ∀ i,A i ↪ B (place i)) (default : ∀ j,B j)

private def fillTuple (x : ∀ i,A i) (j : J) : B j :=
  if h : j ∈ Set.range place then
    (congrArg B (Classical.choose_spec h)).mp (letter (Classical.choose h) (x (Classical.choose h)))
  else default j

private theorem fillTuple_at (x : ∀ i,A i) (i : I) :
    fillTuple place letter default x (place i) = letter i (x i) := by
  have transport (k : I) (hk : place k = place i) :
      (congrArg B hk).mp (letter k (x k)) = letter i (x i) := by
    have eq := place.injective hk
    subst k
    rfl
  have h : place i ∈ Set.range place := ⟨i,rfl⟩
  rw [fillTuple,dite_eq_left h]
  exact transport _ (Classical.choose_spec h)

/-- Place each register code on its physical coordinate and fill the
other coordinates with their canonical zero letter. -/
def embedTuple : (∀ i,A i) ↪ (∀ j,B j) where
  toFun := fillTuple place letter default
  inj' := by
    intro x y eq
    funext i
    have read := congrFun eq (place i)
    rw [fillTuple_at,fillTuple_at] at read
    exact (letter i).injective read

theorem embedTuple_at (x : ∀ i,A i) (i : I) :
    embedTuple place letter default x (place i) = letter i (x i) :=
  fillTuple_at place letter default x i

theorem embedTuple_outside (x : ∀ i,A i) (j : J) (h : j ∉ Set.range place) :
    embedTuple place letter default x j = default j := by
  change fillTuple place letter default x j = default j
  rw [fillTuple,dite_eq_right h]

theorem embedTuple_mem_range (y : ∀ j,B j) :
    y ∈ Set.range (embedTuple place letter default) ↔
      (∀ j,j ∉ Set.range place → y j = default j) ∧
      (∀ i,∃ x,y (place i) = letter i x) := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨fun j h => embedTuple_outside place letter default x j h,
      fun i => ⟨x i,embedTuple_at place letter default x i⟩⟩
  · rintro ⟨outside,inside⟩
    choose x hx using inside
    refine ⟨x,funext fun j => ?_⟩
    by_cases h : j ∈ Set.range place
    · obtain ⟨i,rfl⟩ := h
      exact (embedTuple_at place letter default x i).trans (hx i).symm
    · exact (embedTuple_outside place letter default x j h).trans (outside j h).symm

end Holant.Oracle.Book

namespace Holant.Quadratic.Mixed.WeylNetwork.Register
open Oracle.Book
open scoped Classical

variable {K J : Type} [Field K] {A : J → Type}
  {d b : ℕ} (R : Register K)

/-- Embed each compact register wire into its physical wire-slot name.
Unoccupied physical coordinates carry the default letter. -/
def physicalNaming (place : Fin R.n ↪ J)
    (letter : ∀ i,R.G i × R.B i ↪ A (place i)) (default : ∀ j,A j)
    (hd : ∀ e,Fintype.card (R.G e) ≤ d)
    (hb : ∀ v,Fintype.card (State R.p R.G v) ≤ b) : R.Naming (∀ j,A j) d b :=
  R.namingOfEmbedding (embedTuple place letter default) hd hb

theorem physicalNaming_at (place : Fin R.n ↪ J)
    (letter : ∀ i,R.G i × R.B i ↪ A (place i)) (default : ∀ j,A j)
    (hd : ∀ e,Fintype.card (R.G e) ≤ d)
    (hb : ∀ v,Fintype.card (State R.p R.G v) ≤ b)
    (z : Label R.G R.B) (i : Fin R.n) :
    (R.physicalNaming place letter default hd hb).encode z (place i) = letter i (z i) :=
  embedTuple_at place letter default z i

theorem physicalNaming_outside (place : Fin R.n ↪ J)
    (letter : ∀ i,R.G i × R.B i ↪ A (place i)) (default : ∀ j,A j)
    (hd : ∀ e,Fintype.card (R.G e) ≤ d)
    (hb : ∀ v,Fintype.card (State R.p R.G v) ≤ b)
    (z : Label R.G R.B) (j : J) (h : j ∉ Set.range place) :
    (R.physicalNaming place letter default hd hb).encode z j = default j :=
  embedTuple_outside place letter default z j h

theorem physicalNaming_active (place : Fin R.n ↪ J)
    (letter : ∀ i,R.G i × R.B i ↪ A (place i)) (default : ∀ j,A j)
    (hd : ∀ e,Fintype.card (R.G e) ≤ d)
    (hb : ∀ v,Fintype.card (State R.p R.G v) ≤ b) (y : ∀ j,A j) :
    ((R.physicalNaming place letter default hd hb).decode y).isSome = true ↔
      (∀ j,j ∉ Set.range place → y j = default j) ∧
      (∀ i,∃ z,y (place i) = letter i z) :=
  (R.namingOfEmbedding_decode (encode := embedTuple place letter default)
    (hd := hd) (hb := hb) y).trans (embedTuple_mem_range place letter default y)

theorem physicalNaming_packet_match (place : Fin R.n ↪ J)
    {T : Fin R.n → Type} (matching : ∀ i,R.G i × R.B i ≃ T i)
    (code : ∀ i,T i ↪ A (place i)) (default : ∀ j,A j)
    (hd : ∀ e,Fintype.card (R.G e) ≤ d)
    (hb : ∀ v,Fintype.card (State R.p R.G v) ≤ b)
    (read : ∀ i,A (place i) → Option (T i))
    (read_code : ∀ i t,read i (code i t) = some t)
    (y : ∀ j,A j) (z : Label R.G R.B)
    (decoded : (R.physicalNaming place
      (fun i => (matching i).toEmbedding.trans (code i)) default hd hb).decode y = some z) :
    ∀ i,read i (y (place i)) = some (matching i (z i)) := by
  let N := R.physicalNaming place
    (fun i => (matching i).toEmbedding.trans (code i)) default hd hb
  have eq : y = N.encode z := (N.inverse y z).mp decoded
  intro i
  rw [eq,R.physicalNaming_at]
  exact read_code i (matching i (z i))

theorem physicalNaming_active_packets (place : Fin R.n ↪ J)
    {T : Fin R.n → Type} (matching : ∀ i,R.G i × R.B i ≃ T i)
    (code : ∀ i,T i ↪ A (place i)) (default : ∀ j,A j)
    (hd : ∀ e,Fintype.card (R.G e) ≤ d)
    (hb : ∀ v,Fintype.card (State R.p R.G v) ≤ b)
    (y : ∀ j,A j) :
    ((R.physicalNaming place (fun i => (matching i).toEmbedding.trans (code i)) default hd hb).decode y).isSome = true ↔
      (∀ j,j ∉ Set.range place → y j = default j) ∧
      (∀ i,∃ z,y (place i) = code i z) := by
  rw [R.physicalNaming_active]
  constructor
  · rintro ⟨outside,inside⟩
    refine ⟨outside,fun i => ?_⟩
    obtain ⟨z,hz⟩ := inside i
    exact ⟨matching i z,hz⟩
  · rintro ⟨outside,inside⟩
    refine ⟨outside,fun i => ?_⟩
    obtain ⟨z,hz⟩ := inside i
    exact ⟨(matching i).symm z,by simpa using hz⟩

end Holant.Quadratic.Mixed.WeylNetwork.Register

namespace Holant.Quadratic.Mixed.WeylNetwork.Register
open Matrix Oracle.Chart.Weyl Oracle.Book
open scoped Classical
attribute [local instance] portFinite portDecidable portGroup

variable {K J : Type} [Field K] [DecidableEq K]
  {A : J → Type} {d b : ℕ} (R : Register K)
  {T : Fin R.n → Type} [∀ e,Fintype (T e)] [∀ e,Nonempty (R.D e)]
  (forward backward : ∀ e,T e → Matrix (R.D e) (R.D e) K)

/-- Match each searched chart to the actual line packet, then encode
the result at the packet's physical wire-slot coordinate. -/
theorem physicalNaming_of_packets
    (place : Fin R.n ↪ J) (code : ∀ e,T e ↪ A (place e)) (default : ∀ j,A j)
    (hd : ∀ e,Fintype.card (R.G e) ≤ d)
    (hb : ∀ v,Fintype.card (State R.p R.G v) ≤ b)
    (up : ∀ e,Fintype.card (R.B e) ≤ Fintype.card (R.D e))
    (size : ∀ e,Fintype.card (T e) = Fintype.card (R.D e) ^ 2)
    (inverse : ∀ e t,(forward e t)ᵀ * backward e t = 1)
    (refines : ∀ e,Refines (R.Q e) (forward e)) :
    ∃ (matchPacket : ∀ e,R.G e × R.B e ≃ T e)
      (scales : ∀ e,R.G e × R.B e → K)
      (N : R.Naming (∀ j,A j) d b),
      (∀ e z, scales e z ≠ 0 ∧
        op (R.P e) (R.U e) (R.V e) z = scales e z • forward e (matchPacket e z) ∧
        partner (R.P e) (R.U e) (R.V e) z = (scales e z)⁻¹ • backward e (matchPacket e z)) ∧
      (∀ z e,N.encode z (place e) = code e (matchPacket e (z e))) ∧
      (∀ z j,j ∉ Set.range place → N.encode z j = default j) ∧
      ∀ z,(R.assemble N).line (N.encode z) =
        R.sample (R.actual forward backward (fun e => matchPacket e (z e))) := by
  choose matchPacket scales match_read using fun e =>
    (R.fitted e).enumerate (R.hB e) (up e) (size e) (inverse e) (refines e)
  let letter (e : Fin R.n) : R.G e × R.B e ↪ A (place e) :=
    (matchPacket e).toEmbedding.trans (code e)
  let N := R.physicalNaming place letter default hd hb
  refine ⟨matchPacket,scales,N,match_read,?_,?_,?_⟩
  · intro z e
    exact R.physicalNaming_at place letter default hd hb z e
  · intro z j h
    exact R.physicalNaming_outside place letter default hd hb z j h
  · intro z
    rw [R.line N z]
    exact R.physical forward backward (u := fun e => scales e (z e)) (fun e => match_read e (z e))

/-- The chosen packet bijections can be used directly in the physical
naming used by the executable decoder. -/
theorem physicalMatching_of_packets
    (place : Fin R.n ↪ J) (code : ∀ e,T e ↪ A (place e)) (default : ∀ j,A j)
    (hd : ∀ e,Fintype.card (R.G e) ≤ d)
    (hb : ∀ v,Fintype.card (State R.p R.G v) ≤ b)
    (up : ∀ e,Fintype.card (R.B e) ≤ Fintype.card (R.D e))
    (size : ∀ e,Fintype.card (T e) = Fintype.card (R.D e) ^ 2)
    (inverse : ∀ e t,(forward e t)ᵀ * backward e t = 1)
    (refines : ∀ e,Refines (R.Q e) (forward e)) :
    ∃ (matching : ∀ e,R.G e × R.B e ≃ T e)
      (scales : ∀ e,R.G e × R.B e → K),
      (∀ e z,scales e z ≠ 0 ∧
        op (R.P e) (R.U e) (R.V e) z = scales e z • forward e (matching e z) ∧
        partner (R.P e) (R.U e) (R.V e) z = (scales e z)⁻¹ • backward e (matching e z)) ∧
      ∀ z,
        let N := R.physicalNaming place (fun e => (matching e).toEmbedding.trans (code e)) default hd hb
        (R.assemble N).line (N.encode z) =
          R.sample (R.actual forward backward (fun e => matching e (z e))) := by
  choose matching scales match_read using fun e =>
    (R.fitted e).enumerate (R.hB e) (up e) (size e) (inverse e) (refines e)
  refine ⟨matching,scales,match_read,?_⟩
  intro z
  dsimp only
  rw [R.line]
  exact R.physical forward backward (u := fun e => scales e (z e)) (fun e => match_read e (z e))

end Holant.Quadratic.Mixed.WeylNetwork.Register
