import Holant.Covers
import Counting.Gadget.Composition

/-! A client of Chenghua Liu's CountingLib, revision ca1db2cbcb3119cdfe7f50ff5aa7cc073cb34680.
We identify the edge variables before invoking the library's substitution
theorem. The occurrence language retains both slots of a loop and all
nullary labels. Only this client imports CountingLib. -/

set_option autoImplicit false
noncomputable section

namespace Holant.CountingLib

open Counting.Model Counting.Gadget Counting.Gadget.Substitution

variable {D B E I J R : Type} {r : I → ℕ} {n : ℕ}

abbrev language (f : (i : I) → (Fin (r i) → D) → R) : Language D R I := ⟨r,f⟩

def occurrence (G : Wiring r (Fin n) E B) (f : (i : I) → (Fin (r i) → D) → R)
    (v : Fin n) : Occurrence (language f) (B ⊕ E) :=
  ⟨G.label v, fun i => Sum.elim (fun x => Sum.inr x.1) Sum.inl (G.pin ⟨v,i⟩)⟩

def network (G : Wiring r (Fin n) E B) (f : (i : I) → (Fin (r i) → D) → R) :
    OpenInstance (language f) B E := ⟨List.ofFn (occurrence G f)⟩

theorem occurrences (G : Wiring r (Fin n) E B) (f : (i : I) → (Fin (r i) → D) → R) :
    (network G f).occurrences.length = n := List.length_ofFn

variable [CommSemiring R] [Fintype D] [Fintype E] [DecidableEq E]

theorem partition_network (G : Wiring r (Fin n) E B) (f : (i : I) → (Fin (r i) → D) → R)
    (x : B → D) : (network G f).partition x = G.eval f x := by
  apply Finset.sum_congr rfl
  intro y _
  simp only [OpenInstance.eval,network,List.map_ofFn,Fin.prod_ofFn,Wiring.term]
  apply Finset.prod_congr rfl
  intro v _
  change f (G.label v) _ = f (G.label v) _
  apply congrArg
  funext i
  change Sum.elim x y (Sum.elim (fun z : E × Bool => Sum.inr z.1) Sum.inl (G.pin ⟨v,i⟩)) =
    Sum.elim (fun z : E × Bool => y z.1) x (G.pin ⟨v,i⟩)
  cases G.pin ⟨v,i⟩ <;> rfl

theorem substitute (G : Wiring r (Fin n) E B) (f : (i : I) → (Fin (r i) → D) → R)
    {L : Language D R J} (P : Gadgets L (language f)) (hp : Realizes P) (x : B → D) :
    (compile P (network G f)).partition x = G.eval f x :=
  (partition_compile P hp _ _).trans (partition_network G f x)

variable [DecidableEq D] {F : Alphabet D}

def presentation (G : Diagram F B) : Presentation (language F.table) B :=
  ⟨G.edges,network G.graph F.table⟩

theorem diagram_table (G : Diagram F B) (x : B → D) :
    (presentation G).table x = G.eval x := partition_network G.graph F.table x

theorem cover_table (G : Holant.Gadget F) (c : Cover) :
    (presentation (G.expand c)).table Empty.elim = c.value G.eval :=
  (diagram_table _ _).trans (G.partition_expand c)

def replacement {L : Language D ℂ I} (P : ∀ i, Diagram F (Fin (L.arity i))) :
    Gadgets (language F.table) L := fun i => presentation (P i)

theorem compile_diagrams {L : Language D ℂ I} (P : ∀ i, Diagram F (Fin (L.arity i)))
    (hp : ∀ i, (P i).eval = L.value i) (G : Wiring L.arity (Fin n) E B) (x : B → D) :
    (compile (replacement (L := L) P) (network G L.value)).partition x = G.eval L.value x := by
  apply substitute
  intro i a
  exact (diagram_table (P i) a).trans (congrFun (hp i) a)

omit [Fintype D] [Fintype E] [DecidableEq E] in
theorem compile_size {L : Language D ℂ I} (P : ∀ i, Diagram F (Fin (L.arity i)))
    (G : Wiring L.arity (Fin n) E B) :
    (compile (replacement (L := L) P) (network G L.value)).occurrences.length =
      ∑ i, (P (G.label i)).vertices := by
  rw [occurrences_length_compile]
  simp only [network,List.map_ofFn,Fin.sum_ofFn,replacement,presentation,List.length_ofFn,
    Function.comp_apply,occurrence]

end Holant.CountingLib

#print axioms Holant.CountingLib.compile_diagrams
#print axioms Holant.CountingLib.cover_table
#print axioms Holant.CountingLib.compile_size
