import Holant.MachineFibrePhysicalPackets
import Holant.ResidueTerminalAlphabet
import Holant.MachineBlockFamilies

/-! Read the physical choice from the same sorted input alphabet used by
the route program. Every subsequent packet and coefficient query can use
this one selected head name. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration.Data.TerminalAlphabet
open Matrix Oracle Oracle.Book Oracle.Chart Oracle.Blocks ClassicalSum
open scoped Classical
attribute [local instance] tupleSort Holant.ClassicalSum.Family.tupleEq

variable {X D : Type} [Fintype D] {enc : X → Word} {S : X → Data D}
  {L : X → Type} [∀ x, Field (L x)] {e : Oracle.Index L} {n w : ℕ} [NeZero n]
  (P : ∀ a : HeadRequest S,Fin n → Matrix D D (L a.1)) (bound : n ≤ w)

abbrev Queries := Query (sort P bound)

abbrev choiceCode := queryCode (sort P bound) enc

def chosen (q : Queries P bound) : (S q.1).C → Fin n := selected P (h := bound) q.1 q.2

omit [NeZero n] in
theorem chosen_live (q : Queries P bound) (a : (S q.1).C) : P ⟨q.1,a⟩ (chosen P bound q a) ≠ 0 :=
  select_live P ⟨q.1,a⟩ (q.2 a)

variable (data : InputData enc S) (ops : e.RingOps false (fun _ => True) enc)
  (entries : ∀ j,MatRead ((wireIndex S).inspect enc) (e.pull Sigma.fst) (fun a => P a j))

include data ops entries in
omit [NeZero n] in
theorem read_chosen {Y : Type} {code : Y → Word} (r : Y → Queries P bound) (a : ∀ y,(S (r y).1).C)
    (hr : Computes code (fun y => choiceCode (enc := enc) P bound (r y)))
    (ha : Read code (fun y => (S (r y).1).wires) a) :
    Tape code (fun _ => Tape.number) (fun y => chosen P bound (r y) (a y)) := by
  have base : Computes code (fun y => enc (r y).1) := (.first _ _ : Computes (choiceCode (enc := enc) P bound)
    (fun q => enc q.1)).read r hr
  have choice : Tape code (fun y => (sort P bound (r y).1).schema.row) (fun y => (r y).2) :=
    hr.snd
  have ordinal := ((catalog P data ops entries bound).read (fun y => (r y).1) base).cell choice ha
  exact read_selected P data ops entries (fun y => (r y).1) a (fun y => (r y).2 (a y)) base ha ordinal.finite

include data ops entries in
theorem chosen_row : Read (choiceCode (enc := enc) P bound) (fun q => functions (S q.1).wires
    (fun _ => Book.fixed (Fin n))) (chosen P bound) := by
  have : Nonempty (Fin n) := ⟨⟨0,NeZero.pos n⟩⟩
  have base : Computes (choiceCode (enc := enc) P bound) (fun q => enc q.1) := .first _ _
  apply Book.tabulate (data.wires.read Sigma.fst base)
  intro Y code r i hr hi
  have names := read_chosen P bound data ops entries r i hr hi
  exact Book.fixed_read (Known.finite (fun j => names.eq (Builds.const _ (Tape.number j)) (fun _ => Tape.number_unique)))

end Holant.Channel.Filtration.Data.TerminalAlphabet
