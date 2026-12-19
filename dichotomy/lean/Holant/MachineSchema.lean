import Holant.MachineRetain
import Holant.MachineExcept
import Holant.MachineElement
import Holant.ClassicalCompiler

/-!
# Bit representation of many-sorted implicit constraints

Indices and letters have independently chosen codes. Passing to the
entries of a unary map or making copies of a sort preserves letter
codes. No global bound on the number of distinct sorts is required.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle
open Encoding Transitions ClassicalSum
open ClassicalSum.Learning (Catalog)

structure Schema where
  I : Type
  D : I → Type
  finite : Fintype I
  eq : DecidableEq I
  finiteD : ∀ i, Fintype (D i)
  eqD : ∀ i, DecidableEq (D i)
  L : Catalog D
  name : I → Word
  letter : ∀ i, D i → Word
  unique : Function.Injective name
  distinct : ∀ i, Function.Injective (letter i)

attribute [instance] Schema.finite Schema.eq Schema.finiteD Schema.eqD

namespace Schema
variable (S : Schema)

def entry (p : Sigma S.D) := push (S.name p.1) (S.letter p.1 p.2)

theorem entry_injective : Function.Injective S.entry := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  obtain ⟨hi,hb⟩ := push_eq.mp h
  have t : i = j := S.unique hi
  subst j
  exact congrArg (Sigma.mk i) (S.distinct _ hb)

def entries : Schema where
  I := Sigma S.D
  D := Entry S.D
  finite := inferInstance
  eq := inferInstance
  finiteD p := S.finiteD p.1
  eqD p := S.eqD p.1
  L := S.L.entries
  name := S.entry
  letter p := S.letter p.1
  unique := S.entry_injective
  distinct p := S.distinct p.1

def copies (n : ℕ) : Schema where
  I := Fin n × S.I
  D := Learning.Copies S.D n
  finite := inferInstance
  eq := inferInstance
  finiteD p := S.finiteD p.2
  eqD p := S.eqD p.2
  L := S.L.copies n
  name := Tape.pair Tape.number S.name
  letter p := S.letter p.2
  unique := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    obtain ⟨hi,hb⟩ := push_eq.mp h
    exact Prod.ext (Fin.ext (unary_eq.mp hi)) (S.unique hb)
  distinct p := S.distinct p.2

def key (k : Key S.D) :=
  push (S.name k.1) (Tape.pair (S.letter k.1) (S.letter k.1) k.2)

def tuple {A : S.I → Type} (a : ∀ i, A i → Word) (x : ∀ i, A i) : Word :=
  vector (fun k => a (S.L.order.symm k) (x (S.L.order.symm k)))

def row := S.tuple S.letter
def pins := S.tuple (fun i => Tape.opt (S.letter i))
def table : Table S.D → Word := S.entries.row
def subset : Finset S.I → Word := S.tuple (fun _ => Tape.bit) ∘
  (fun s i => decide (i ∈ s))

theorem tuple_injective {A : S.I → Type} {a : ∀ i, A i → Word}
    (h : ∀ i, Function.Injective (a i)) : Function.Injective (S.tuple a) := by
  intro x y eq
  funext i
  apply h i
  obtain ⟨j,rfl⟩ := S.L.order.symm.surjective i
  exact congrFun (vector_injective eq) j

theorem row_injective : Function.Injective S.row := S.tuple_injective S.distinct

theorem ordered : S.L.indices.dedup = List.ofFn S.L.order.symm := by
  apply List.ext_getElem (by rw [S.L.count,List.length_ofFn])
  intro i hi hj
  rw [List.getElem_ofFn]
  rfl

def width (d : ℕ) : Prop := ∀ i, (S.L.values i).length ≤ d ∧
  (∀ v, (S.letter i v).length ≤ d)

theorem row_bound {d : ℕ} (h : S.width d) (x : Row S.D) :
    (S.row x).length ≤ Fintype.card S.I * (2*d+1) :=
  vector_size _ (fun _ => (h _).2 _)

end Schema

variable {X : Type}

structure Catalogued (enc : X → Word) (S : X → Schema) (d : ℕ) : Prop where
  narrow : ∀ x, (S x).width d
  indices : Tape enc (fun x => Tape.array (S x).name) (fun x => (S x).L.indices)
  values : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (i : ∀ y, (S (r y)).I),
    Computes code (fun y => enc (r y)) → Tape code (fun y => (S (r y)).name) i →
    Tape code (fun y => Tape.array ((S (r y)).letter (i y))) (fun y => (S (r y)).L.values (i y))

end Holant.Oracle
