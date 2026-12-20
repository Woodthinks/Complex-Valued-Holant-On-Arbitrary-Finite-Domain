import Holant.MachineRegisteredSectorTuple
import Holant.MachineFiniteTags

/-! Number the names in a sector consecutively, putting the occupied
packet first. In the physical tuple alphabet a valid registered packet
letter then has one selected digit below the packet count and zeroes
elsewhere. These tests do not require the physical numbering on tape. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section

namespace Holant.Oracle.RegisteredReset.Ordinal
open scoped Classical

/-- Extend an already chosen numbering of a subpacket without changing
any of its names. The remaining physical labels are free to be numbered
in any order. -/
theorem extend_numbering {I A B : Type} [Fintype A] [Fintype B]
    (h : Fintype.card A = Fintype.card B) (p : I ↪ A) (q : I ↪ B) :
    ∃ e : A ≃ B,∀ i,e (p i) = q i := by
  let l := Equiv.ofInjective p p.injective
  let r := Equiv.ofInjective q q.injective
  let s := Equiv.sumCompl (fun a => a ∈ Set.range p)
  let t := Equiv.sumCompl (fun b => b ∈ Set.range q)
  have rest : Fintype.card {a // a ∉ Set.range p} = Fintype.card {b // b ∉ Set.range q} := by
    have left := Fintype.card_congr s
    have right := Fintype.card_congr t
    have used := Fintype.card_congr (l.symm.trans r)
    rw [Fintype.card_sum] at left right
    exact Nat.add_left_cancel ((congrArg (· + Fintype.card {a // a ∉ Set.range p}) used.symm).trans
      (left.trans (h.trans right.symm)))
  let e := Fintype.equivOfCardEq rest
  refine ⟨s.symm.trans ((Equiv.sumCongr (l.symm.trans r) e).trans t),fun i => ?_⟩
  change t ((Equiv.sumCongr (l.symm.trans r) e) (s.symm (s (.inl (l i))))) = q i
  rw [s.symm_apply_apply]
  change t (.inl (r (l.symm (l i)))) = q i
  rw [l.symm_apply_apply]
  rfl

variable {n m k : ℕ} (s : Sizes n m) (t : Fin n)

/-- Number a physical sector with the packet in the first `k` positions.
For an unmarked sector take `k = 1` and put the identity in position zero. -/
theorem number_packet {A : Type} [Fintype A] (packet : Fin k ↪ A)
    (count : Fintype.card A = (s t).val + 1) (short : k ≤ (s t).val + 1) :
    ∃ e : Fin ((s t).val + 1) ≃ A,∀ i,e (Fin.castLE short i) = packet i :=
  extend_numbering (by rw [Fintype.card_fin,count])
    ⟨Fin.castLE short,fun _ _ eq => Fin.ext (congrArg (fun a : Fin ((s t).val + 1) => a.val) eq)⟩ packet

def zeroLetter : Letter s := (number s).symm (blank s)

def selected (u : Letter s) : Fin ((s t).val + 1) := number s u t

def pack (short : k ≤ (s t).val + 1) : Fin k ↪ Letter s where
  toFun i := (number s).symm (Function.update (blank s) t (Fin.castLE short i))
  inj' := by
    intro i j eq
    have h := congrFun ((number s).symm.injective eq) t
    simp only [Function.update_self] at h
    exact Fin.ext (congrArg (fun a : Fin ((s t).val + 1) => a.val) h)

theorem selected_pack (short : k ≤ (s t).val + 1) (i : Fin k) :
    selected s t (pack s t short i) = Fin.castLE short i := by
  change number s ((number s).symm (Function.update (blank s) t (Fin.castLE short i))) t = _
  rw [Equiv.apply_symm_apply,Function.update_self]

theorem clear_pack (short : k ≤ (s t).val + 1) (i : Fin k) :
    clear s t (pack s t short i) = pack s t short i := by
  unfold clear
  rw [show number s (pack s t short i) t = _ from selected_pack s t short i]
  rfl

theorem clear_zero : clear s t (zeroLetter s) = zeroLetter s := by
  simp [clear,zeroLetter]

theorem pack_iff (short : k ≤ (s t).val + 1) (u : Letter s) :
    (∃ i,u = pack s t short i) ↔ clear s t u = u ∧ (selected s t u).val < k := by
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨clear_pack s t short i,by rw [selected_pack]; exact i.isLt⟩
  · rintro ⟨fixed,live⟩
    exact ⟨⟨(selected s t u).val,live⟩,fixed.symm⟩

/-- A total packet query; only words passing `pack_iff` contribute. -/
def packetIndex (live : 0 < k) (u : Letter s) : Fin k :=
  if h : (selected s t u).val < k then ⟨_,h⟩ else ⟨0,live⟩

theorem packetIndex_pack (short : k ≤ (s t).val + 1) (live : 0 < k) (i : Fin k) :
    packetIndex s t live (pack s t short i) = i := by
  unfold packetIndex
  have h : (selected s t (pack s t short i)).val < k := by rw [selected_pack]; exact i.isLt
  rw [dite_eq_left h]
  exact Fin.ext (congrArg (fun a : Fin ((s t).val + 1) => a.val) (selected_pack s t short i))

section Machine

variable {X : Type} {enc : X → Word} {profile : X → Sizes n m} {tag : X → Fin n}
  {u : ∀ x,Letter (profile x)} {count : X → ℕ}
  (sizes : Tests enc profile) (choice : Tests enc tag)
  (letter : Tape enc (fun x => Tape.number (n := size (profile x))) u)

include sizes letter in
theorem blank_test : Tests enc (fun x => u x = zeroLetter (profile x)) :=
  (letter.finite.eq (sizes.number (fun r => (zeroLetter r).val))).iff
    (fun _ => Fin.ext_iff.symm)

include sizes choice letter in
theorem selected_read : Counts enc (fun x => (selected (profile x) (tag x) (u x)).val) := by
  have data := sizes.typed (A := Labels) (a := fun x => number (profile x) (u x))
    (d := m ^ n) (by simpa only [number,Equiv.apply_symm_apply] using letter.finite)
    (fun x => bound (profile x))
  exact (data.map₂ choice (fun p t => (p.2 t).val)).number id

include sizes choice letter in
theorem pack_test (short : ∀ x,count x ≤ (profile x (tag x)).val + 1)
    (read : Counts enc count) :
    Tests enc (fun x => ∃ i,u x = pack (profile x) (tag x) (short x) i) := by
  have fixed := readLookup (fun p : Sizes n m × Fin n => size p.1)
    (fun p => positive p.1) (fun p => clear p.1 p.2) (fun x => (profile x,tag x))
    u (sizes.map₂ choice Prod.mk) letter
  have exactly := fixed.eq letter (fun _ => Tape.number_unique)
  exact (exactly.and ((selected_read sizes choice letter).lt read)).iff
    fun x => (pack_iff (profile x) (tag x) (short x) (u x)).symm

include sizes choice letter in
theorem packetIndex_read (live : ∀ x,0 < count x) (read : Counts enc count) :
    Counts enc (fun x => (packetIndex (profile x) (tag x) (live x) (u x)).val) := by
  have value := selected_read sizes choice letter
  apply ((value.lt read).select value (Builds.const _ (Encoding.unary 0))).congr
  intro x
  dsimp only
  unfold packetIndex
  by_cases h : (selected (profile x) (tag x) (u x)).val < count x
  · rw [ite_eq_left h,dite_eq_left h]
  · rw [ite_eq_right h,dite_eq_right h]

end Machine
end Holant.Oracle.RegisteredReset.Ordinal
