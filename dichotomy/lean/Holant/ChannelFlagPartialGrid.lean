import Holant.ChannelFlagSpinReadout
import Holant.ChannelFlagPaintedCheck

/-!
# Coordinate grids on the occupied subspace

An edge can keep inactive coordinates. Represent the entire unused
complement by one extra sector with one position. It is absent for a full
support. This convention keeps the same ambient dimension on every edge.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Holant.Channel.Filtration.ReplayOp.PartialGrid

open Controlled Controlled.Axes Link
open scoped Classical

variable {J I D : Type} {T : J → I → Type}
    (e : (Σ j,Word (T j)) ↪ D)

abbrev Extra := {d : D // d ∉ Set.range e}
abbrev Tag := {_u : Unit // Nonempty (Extra e)}
abbrev Block := J ⊕ Tag e

def Pos : Block e → Type
  | .inl _ => I
  | .inr _ => Unit

def X : ∀ b : Block e,Pos e b → Type
  | .inl j => T j
  | .inr _ => fun _ => Extra e

def send : (Σ b,Word (X e b)) → D
  | ⟨.inl j,x⟩ => e ⟨j,x⟩
  | ⟨.inr _,x⟩ => (x ()).val

theorem bijective : Function.Bijective (send e) := by
  constructor
  · rintro ⟨j,x⟩ ⟨l,y⟩ h
    rcases j with j|j <;> rcases l with l|l
    · exact congrArg (fun p : Σ j,Word (T j) => (⟨.inl p.1,p.2⟩ : Σ b,Word (X e b)))
        (e.injective (show e ⟨j,x⟩ = e ⟨l,y⟩ from h))
    · exact ((y ()).property ⟨⟨j,x⟩,h⟩).elim
    · exact ((x ()).property ⟨⟨l,y⟩,h.symm⟩).elim
    · have eq := Subsingleton.elim j l
      subst l
      have ex : x = y := funext fun i => by cases i; exact Subtype.ext h
      rw [ex]
  intro d
  by_cases hd : d ∈ Set.range e
  · obtain ⟨⟨j,x⟩,rfl⟩ := hd
    exact ⟨⟨.inl j,x⟩,rfl⟩
  let z : Extra e := ⟨d,hd⟩
  exact ⟨⟨.inr ⟨(),⟨z⟩⟩,fun _ => z⟩,rfl⟩

def cover : (Σ b,Word (X e b)) ≃ D := Equiv.ofBijective _ (bijective e)
def slot (j : J) : Word (T j) ↪ D := Controlled.Sum.slot (cover e) (.inl j)

variable (m : ∀ j i,T j i → D) (spare : D)

def labels : ∀ b i,X e b i → D
  | .inl j => m j
  | .inr _ => fun _ _ => spare

variable [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
    [Fintype D] [DecidableEq D] [finT : ∀ j i,Fintype (T j i)] [decT : ∀ j i,DecidableEq (T j i)]
    [neT : ∀ j i,Nonempty (T j i)]

def format : Format D where
  Block := Block e
  Pos := Pos e
  fp := fun b => match b with
    | .inl _ => inferInstanceAs (Fintype I)
    | .inr _ => inferInstanceAs (Fintype Unit)
  dp := fun b => match b with
    | .inl _ => inferInstanceAs (DecidableEq I)
    | .inr _ => inferInstanceAs (DecidableEq Unit)
  X := X e
  fx := fun b => match b with
    | .inl j => fun i => finT j i
    | .inr _ => fun _ => inferInstanceAs (Fintype (Extra e))
  dx := fun b => match b with
    | .inl j => fun i => decT j i
    | .inr _ => fun _ => inferInstanceAs (DecidableEq (Extra e))
  nx := fun b => match b with
    | .inl j => fun i => neT j i
    | .inr t => fun _ => t.property
  cover := cover e
  mark := labels e m spare

variable {p : D → D}

theorem refines (hs : ∀ d,d ∉ Set.range e → p d = spare)
    (hr : ∀ j (x y : Word (T j)),(∀ i,m j i (x i) = m j i (y i)) →
      p (slot e j x) = p (slot e j y)) :
    (format e m spare).Refines p := by
  intro b
  change Block e at b
  rcases b with j|t
  · exact hr j
  intro x y _
  exact (hs _ (x ()).property).trans (hs _ (y ()).property).symm

theorem marked (ha : ∀ j, Additive (slot e j) p (m j)) :
    Marked (format e m spare) p := by
  intro b
  change Block e at b
  rcases b with j|t
  · exact ha j
  exact ⟨fun _ => 0,fun _ _ => 0,0,by simp,fun _ _ _ hn => (hn rfl).elim⟩

end Holant.Channel.Filtration.ReplayOp.PartialGrid
