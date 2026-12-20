import Holant.ResidueTerminalLineAlphabet
import Holant.MachineFlatMap

/-! Scope of an incident line test. Each occurrence contributes a
block letter and its list of packet letters. There is no requirement
that occurrences of the same edge have distinct names. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration.Data
open Oracle Oracle.Book Physical

variable {D X : Type} [Fintype D] (M : Data D) (a : ℕ) (A : Type)

def siteScope (v : M.W) : List (M.C ⊕ (M.C × Fin a) ⊕ A) :=
  (M.pos v).entries.flatMap fun i =>
    let c := edge M.pin v i
    Sum.inl c :: (List.finRange a).map (fun t => .inr (.inl (c,t)))

omit [Fintype D] in
theorem siteScope_in (v : M.W) (i : M.I v) :
    Sum.inl (edge M.pin v i) ∈ M.siteScope a A v ∧
    ∀ t,Sum.inr (Sum.inl (edge M.pin v i,t)) ∈ M.siteScope a A v := by
  refine ⟨List.mem_flatMap.mpr ⟨i,(M.pos v).complete i,List.mem_cons_self⟩,fun t => ?_⟩
  exact List.mem_flatMap.mpr ⟨i,(M.pos v).complete i,List.mem_cons_of_mem _
    (List.mem_map.mpr ⟨t,List.mem_finRange t,rfl⟩)⟩

omit [Fintype D] in
theorem siteScope_length (v : M.W) :
    (M.siteScope a A v).length = Fintype.card (M.I v) * (a+1) := by
  have len := Fintype.card_congr (M.pos v).order
  rw [Fintype.card_fin] at len
  rw [siteScope,len]
  induction (M.pos v).entries with
  | nil => simp
  | cons i t ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,List.length_map,
      List.length_finRange,ih,List.length_cons,Nat.succ_mul,add_comm]

variable {S : X → Data D} {enc : X → Word}

theorem siteScope_read (data : InputData enc S) {Y : Type} {code : Y → Word}
    (r : Y → X) (v : ∀ y,(S (r y)).W)
    (hr : Computes code (fun y => enc (r y))) (hv : Read code (fun y => (S (r y)).nodes) v)
    {B : Y → Type} (aux : ∀ y,B y → Word) :
    Tape code (fun y => Tape.array (Tape.sumCode (S (r y)).wires.name
      (Tape.sumCode (TerminalLineAlphabet.registerBook (S := S) (a := a) (r y)).name (aux y))))
      (fun y => (S (r y)).siteScope a (B y) (v y)) := by
  unfold siteScope
  apply (data.pos r v hr hv).flatMap
  intro Z src s i hs hi
  have wire := (data.pin (r ∘ s) (fun y => v (s y)) i (hr.read s hs) (hv.read s hs) hi).1
  apply Tape.cons
  · exact Tape.inl _ wire
  apply (Tape.range (.const _ a)).map
  intro U out t j ht hj
  exact Tape.inr _ (Tape.inl _ (Book.pair (wire.read t ht) hj))

end Holant.Channel.Filtration.Data
