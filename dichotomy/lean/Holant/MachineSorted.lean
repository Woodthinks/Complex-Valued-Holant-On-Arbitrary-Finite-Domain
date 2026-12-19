import Holant.MachineAux
import Holant.ClassicalLayout

/-!
# Sort lists for physical, line and auxiliary positions

Positions have independent names and local alphabet orders. A coproduct
prepends one tag bit to the name and leaves every letter code unchanged.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle
open Encoding Transitions ClassicalSum
attribute [local instance] tupleSort Holant.ClassicalSum.Family.tupleEq

namespace Tape
variable {A B : Type}

def sumCode (a : A → Word) (b : B → Word) : A ⊕ B → Word
  | .inl t => false :: a t
  | .inr t => true :: b t

theorem sumCode_unique {a : A → Word} {b : B → Word}
    (ha : Function.Injective a) (hb : Function.Injective b) :
    Function.Injective (sumCode a b) := by
  rintro (x|x) (y|y) h <;> simp [sumCode,ha.eq_iff,hb.eq_iff] at h <;> subst_vars <;> rfl

variable {X : Type} {enc : X → Word} {U V W : X → Type}
variable {u : ∀ x, U x → Word} {v : ∀ x, V x → Word} {w : ∀ x, W x → Word}
variable {l : ∀ x, U x} {r : ∀ x, V x} {j : ∀ x, W x} {z : ∀ x, U x ⊕ V x}

theorem inl (v : ∀ x, V x → Word) (h : Tape enc u l) :
    Tape enc (fun x => sumCode (u x) (v x)) (fun x => Sum.inl (l x)) :=
  (Builds.const _ [false]).append h.build

theorem inr (u : ∀ x, U x → Word) (h : Tape enc v r) :
    Tape enc (fun x => sumCode (u x) (v x)) (fun x => Sum.inr (r x)) :=
  (Builds.const _ [true]).append h.build

theorem splitSum (h : Tape enc (fun x => sumCode (u x) (v x)) z)
    (hl : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (a : ∀ y, U (r y)),
      Computes code (fun y => enc (r y)) → Tape code (fun y => u (r y)) a →
      (∀ y, z (r y) = .inl (a y)) → Tape code (fun y => w (r y)) (fun y => j (r y)))
    (hr : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (a : ∀ y, V (r y)),
      Computes code (fun y => enc (r y)) → Tape code (fun y => v (r y)) a →
      (∀ y, z (r y) = .inr (a y)) → Tape code (fun y => w (r y)) (fun y => j (r y))) :
    Tape enc w j := by
  have g : Tape enc (fun x => err (u x) (v x)) (fun x => decodeSum (z x)) :=
    h.cast (fun x => by cases z x <;> rfl)
  apply g.splitExcept
  · intro Y code r t ha ht he
    apply hl r t ha ht
    intro y
    have a := he y
    cases e : z (r y) <;> simp [e,decodeSum] at a
    exact congrArg Sum.inl a
  · intro Y code r t ha ht he
    apply hr r t ha ht
    intro y
    have a := he y
    cases e : z (r y) <;> simp [e,decodeSum] at a
    exact congrArg Sum.inr a

end Tape

variable {σ : Type} (D : σ → Type)

structure Sorted where
  I : Type
  finite : Fintype I
  eq : DecidableEq I
  sort : I → σ
  L : Learning.Catalog (D ∘ sort)
  name : I → Word
  letter : ∀ i, D (sort i) → Word
  unique : Function.Injective name
  distinct : ∀ i, Function.Injective (letter i)

attribute [instance] Sorted.finite Sorted.eq
variable {D}

namespace Sorted
variable (U V : Sorted D)

def sum : Sorted D where
  I := U.I ⊕ V.I
  finite := inferInstance
  eq := inferInstance
  sort := Sum.elim U.sort V.sort
  L :=
    { indices := U.L.indices.map Sum.inl ++ V.L.indices.map Sum.inr
      complete := by
        rintro (i|j)
        · exact List.mem_append_left _ (List.mem_map.mpr ⟨i,U.L.complete _,rfl⟩)
        · exact List.mem_append_right _ (List.mem_map.mpr ⟨j,V.L.complete _,rfl⟩)
      values := fun x => match x with
        | .inl i => U.L.values i
        | .inr i => V.L.values i
      full := by
        rintro (i|j)
        · exact U.L.full i
        · exact V.L.full j }
  name := Tape.sumCode U.name V.name
  unique := Tape.sumCode_unique U.unique V.unique
  letter := fun x => match x with
    | .inl i => U.letter i
    | .inr i => V.letter i
  distinct := by
    rintro (i|j)
    · exact U.distinct i
    · exact V.distinct j

variable [∀ t, Fintype (D t)] [∀ t, DecidableEq (D t)]

def schema : Schema where
  I := U.I
  D := D ∘ U.sort
  finite := U.finite
  eq := U.eq
  finiteD := inferInstance
  eqD := inferInstance
  L := U.L
  name := U.name
  letter := U.letter
  unique := U.unique
  distinct := U.distinct

end Sorted

variable {X : Type} {σ : X → Type} {D : ∀ x, σ x → Type}
variable [∀ x t, Fintype (D x t)] [∀ x t, DecidableEq (D x t)]
variable {enc : X → Word} {U V : ∀ x, Sorted (D x)} {d : ℕ}

theorem Catalogued.sortedSum (h : Catalogued enc (fun x => (U x).schema) d)
    (k : Catalogued enc (fun x => (V x).schema) d) :
    Catalogued enc (fun x => ((U x).sum (V x)).schema) d where
  narrow := by
    intro x
    rintro (i|j)
    · exact h.narrow x i
    · exact k.narrow x j
  indices := by
    apply Tape.append
    · apply h.indices.map
      exact fun _ _ _ hi => hi.inl _
    · apply k.indices.map
      exact fun _ _ _ hi => hi.inr _
  values := by
    intro Y code r i hr hi
    change Tape code (fun y => Tape.sumCode (U (r y)).name (V (r y)).name) i at hi
    apply hi.splitSum
    · intro Z src q t hq ht he
      apply (h.values (r ∘ q) t (hr.read _ hq) ht).cast
      intro z
      rw [he]
      rfl
    · intro Z src q t hq ht he
      apply (k.values (r ∘ q) t (hr.read _ hq) ht).cast
      intro z
      rw [he]
      rfl

end Holant.Oracle
