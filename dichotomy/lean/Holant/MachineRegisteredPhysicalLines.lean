import Holant.MachineRegisteredPhysicalNames
import Holant.MachineRegisteredOrdinalSupport

/-! On a wire with a disjoint union of physical line packets, each
letter has its own block label. A slot with no registered wire has
just its identity line in the chosen block. Hence a single comparison
per slot detects the domain of the register decoder. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace Holant.Oracle.RegisteredReset

def direct (A : Type) [Fintype A] : RegisteredReset A where
  Selected := A
  Spectator := Unit
  split := (Equiv.prodPUnit A).symm
  blank := ()

theorem direct_reset {A : Type} [Fintype A] (u : A) : (direct A).reset u = u := rfl

end Holant.Oracle.RegisteredReset

namespace Holant.Quadratic.Mixed.WeylNetwork.Register
open scoped Classical

variable {K J : Type} [Field K] [DecidableEq K] {d b : ℕ} {A : J → Type}
  (R : Register K) (place : Fin R.n ↪ J) {T : Fin R.n → Type}
  (matching : ∀ i,R.G i × R.B i ≃ T i)
  (code : ∀ i,T i ↪ A (place i)) (default : ∀ j,A j)
  (hd : ∀ i,Fintype.card (R.G i) ≤ d)
  (hb : ∀ v,Fintype.card (State R.p R.G v) ≤ b)

local notation "nom" => (Register.physicalNaming R place
  (fun i => Function.Embedding.trans (Equiv.toEmbedding (matching i)) (code i)) default hd hb)

theorem physicalNaming_line (row : ∀ j,A j) (test : Prop) [Decidable test]
    (active : ((nom).decode row).isSome = true ↔ test)
    (read : ∀ i,A (place i) → T i) (ok : ∀ i z,read i (code i z) = z)
    (table : (∀ i,T i) → K)
    (encoded : ∀ z,(R.assemble nom).line ((nom).encode z) = table (fun i => matching i (z i))) :
    (R.assemble nom).line row = if test then table (fun i => read i (row (place i))) else 0 := by
  refine (R.assemble nom).line_of_packet row test active (fun z i => matching i (z i))
    _ ?_ table encoded
  intro z eq
  have selected := ((nom).inverse row z).mp eq
  funext i
  erw [selected,R.physicalNaming_at]
  exact ok i (matching i (z i))

end Holant.Quadratic.Mixed.WeylNetwork.Register

namespace Holant.Channel.Filtration.Data.TerminalLineAlphabet
open Matrix Oracle Oracle.Book Oracle.Routing ClassicalSum
  Quadratic.Mixed Quadratic.Mixed.WeylNetwork
open scoped Classical
attribute [local instance] tupleSort Family.tupleEq

variable {X D L : Type} [Fintype D] [Field L] {S : X → Data D}
  {K : X → Type} [∀ x,Field (K x)] {d a l w b u : ℕ}
  (P : ∀ q : HeadRequest S,Fin d → Matrix D D (K q.1))
  (lineCount : ∀ x,(S x).C → Fin a → Fin d → ℕ)
  (bound : d ≤ u)
  (q : TerminalAlphabet.Queries P bound)

def SameSector (k : (S q.1).C × Fin a) (word : Fin (keys (l := l) P lineCount q.1 k).length) : Prop :=
  ∃ j : Fin l,select (l := l) P lineCount q.1 k word =
    some (TerminalAlphabet.chosen P bound q k.1,j)

theorem sameSector_iff (k : (S q.1).C × Fin a) (word : Fin (keys (l := l) P lineCount q.1 k).length) :
    SameSector (l := l) P lineCount bound q k word ↔
      ∃ j : Fin l,selectFor (l := l) P lineCount q.1 k
        (TerminalAlphabet.chosen P bound q k.1) True word = some (some j) :=
  exists_congr fun j => (selectFor_registered P lineCount q.1 k _ word j).symm

theorem sameSector_packet (k : (S q.1).C × Fin a)
    (small : lineCount q.1 k.1 k.2 (TerminalAlphabet.chosen P bound q k.1) ≤ l)
    (word : Fin (keys (l := l) P lineCount q.1 k).length) :
    SameSector (l := l) P lineCount bound q k word ↔ ∃ j,word = selectedPacketCode (l := l) P lineCount bound q k small j := by
  rw [sameSector_iff,selectedPacketCode_range P lineCount bound q k small word]
  constructor <;> rintro ⟨j,h⟩ <;> exact ⟨j,h.symm⟩

variable [NeZero d] [NeZero l]
  (positive : ∀ z : TerminalAlphabet.Queries P bound,∀ k : (S z.1).C × Fin a,
    0 < lineCount z.1 k.1 k.2 (TerminalAlphabet.chosen P bound z k.1))

def identityRow (k : (S q.1).C × Fin a) : Fin (keys (l := l) P lineCount q.1 k).length :=
  identityCode P lineCount q.1 k (TerminalAlphabet.chosen P bound q k.1)
    (TerminalAlphabet.chosen_live P bound q k.1) (positive q k)

omit [NeZero d] in
theorem sameSector_identity (k : (S q.1).C × Fin a)
    (single : lineCount q.1 k.1 k.2 (TerminalAlphabet.chosen P bound q k.1) = 1)
    (word : Fin (keys (l := l) P lineCount q.1 k).length) :
    SameSector (l := l) P lineCount bound q k word ↔ word = identityRow (l := l) P lineCount bound q positive k := by
  rw [identityRow,← identityCode_unique,selectFor_padded]
  constructor
  · rintro ⟨j,h⟩
    have small := (selected_live P lineCount q.1 k word h).2
    rw [single] at small
    exact ⟨j,by omega,h⟩
  · rintro ⟨j,_,h⟩
    exact ⟨j,h⟩

variable (R : Register L) (place : Fin R.n ↪ (S q.1).C × Fin a)
  (small : ∀ i,lineCount q.1 (place i).1 (place i).2
    (TerminalAlphabet.chosen P bound q (place i).1) ≤ l)
  (matching : ∀ i,R.G i × R.B i ≃ Fin (lineCount q.1 (place i).1 (place i).2
    (TerminalAlphabet.chosen P bound q (place i).1)))
  (hd : ∀ i,Fintype.card (R.G i) ≤ d)
  (hb : ∀ v,Fintype.card (Quadratic.Mixed.State R.p R.G v) ≤ b)
  (single : ∀ k : (S q.1).C × Fin a,k ∉ Set.range place →
    lineCount q.1 k.1 k.2 (TerminalAlphabet.chosen P bound q k.1) = 1)
  (row : ∀ k,Fin (keys (l := l) P lineCount q.1 k).length)

local notation "directName" => (Register.physicalNaming R place
  (fun i => (Function.Embedding.trans (Equiv.toEmbedding (matching i))
    (selectedPacketCode (l := l) P lineCount bound q (place i) (small i))))
  (identityRow (l := l) P lineCount bound q positive) hd hb)

include single in
omit [NeZero d] in
theorem directNaming_active :
    ((directName).decode row).isSome = true ↔ ∀ k,SameSector (l := l) P lineCount bound q k (row k) := by
  rw [R.physicalNaming_active_packets]
  constructor
  · rintro ⟨outside,inside⟩ k
    by_cases member : k ∈ Set.range place
    · obtain ⟨i,rfl⟩ := member
      exact (sameSector_packet P lineCount bound q (place i) (small i) _).mpr (inside i)
    · exact (sameSector_identity P lineCount bound q positive k (single k member) _).mpr
        (outside k member)
  · intro good
    exact ⟨fun k absent =>
      (sameSector_identity P lineCount bound q positive k (single k absent) _).mp (good k),
      fun i => (sameSector_packet P lineCount bound q (place i) (small i) _).mp (good (place i))⟩

variable [DecidableEq L]

include single in
omit [NeZero d] in
theorem directNaming_line
    (table : (∀ i,Fin (lineCount q.1 (place i).1 (place i).2
      (TerminalAlphabet.chosen P bound q (place i).1))) → L)
    (encoded : ∀ z,(R.assemble directName).line ((directName).encode z) = table (fun i => matching i (z i))) :
    (R.assemble directName).line row =
      if ∀ k,SameSector (l := l) P lineCount bound q k (row k) then
        table (fun i => selectedPacketTotal (l := l) P lineCount bound q (place i) (row (place i))
          (positive q (place i))) else 0 := by
  have act := directNaming_active (l := l) P lineCount bound q positive R place small matching hd hb single row
  exact R.physicalNaming_line (A := fun k => Fin (keys (l := l) P lineCount q.1 k).length)
    place matching
    (fun i => selectedPacketCode (l := l) P lineCount bound q (place i) (small i))
    (identityRow (l := l) P lineCount bound q positive) hd hb row
    (∀ k,SameSector (l := l) P lineCount bound q k (row k))
    act
    (fun i a => selectedPacketTotal (l := l) P lineCount bound q (place i) a (positive q (place i)))
    (fun i => selectedPacketTotal_code (l := l) P lineCount bound q (place i) (small i)
      (positive q (place i))) table encoded

include single in
omit [NeZero d] in
theorem directNaming_support {V : Type} [Fintype V]
    (factor : V → (∀ i,Fin (lineCount q.1 (place i).1 (place i).2
      (TerminalAlphabet.chosen P bound q (place i).1))) → L)
    (encoded : ∀ z,(R.assemble directName).line ((directName).encode z) =
      ∏ v,factor v (fun i => matching i (z i))) :
    (R.assemble directName).line row ≠ 0 ↔
      (∀ k,SameSector (l := l) P lineCount bound q k (row k)) ∧
      ∀ v,factor v (fun i => selectedPacketTotal (l := l) P lineCount bound q (place i)
        (row (place i)) (positive q (place i))) ≠ 0 := by
  rw [directNaming_line (l := l) P lineCount bound q positive R place small matching hd hb single row
    (fun z => ∏ v,factor v z) encoded]
  by_cases h : ∀ k,SameSector (l := l) P lineCount bound q k (row k) <;> simp [h,Finset.prod_ne_zero_iff]

end Holant.Channel.Filtration.Data.TerminalLineAlphabet
