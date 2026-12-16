import Holant.ChannelSupport

/-!
# Directed returns on isometric subspaces

A slot remembers the distinction between the active coordinates and the
ambient boundary. The identity on active coordinates lifts to the support
projection. Each allowable operation is justified on the ambient wires.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Register

open Matrix Interpolation Cook.Directed Mixing
open scoped Kronecker

variable {C D X Y Z U : Type} {A : Bundle C}

structure Slot (C D X : Type) where
  Y : Type
  loc : Placement C D Y
  fin : Fintype X
  de : DecidableEq X
  amb : Fintype Y
  inc : Matrix Y X ℂ

namespace Slot

def pair (p : Slot C D X) (q : Slot C D Y) : Slot C D (X × Y) :=
  letI := p.fin
  letI := q.fin
  letI := p.de
  letI := q.de
  letI := p.amb
  letI := q.amb
  ⟨p.Y × q.Y,p.loc.pair q.loc,inferInstance,inferInstance,inferInstance,p.inc ⊗ₖ q.inc⟩

variable [Fintype C] [DecidableEq C] [Fintype D]

def Valid (p : Slot C D X) (S : Set (Gate A D)) : Prop :=
  letI := p.fin
  letI := p.de
  letI := p.amb
  p.incᴴ * p.inc = 1 ∧ p.loc.Allows S (p.inc * p.incᴴ)

def gates (p : Slot C D X) (S : Set (Gate A D)) :=
  letI := p.fin
  {M : Op X | p.loc.Allows S (expand p.inc M)}

variable {p : Slot C D X} {q : Slot C D Y} {S : Set (Gate A D)}

theorem Valid.paired (h : p.Valid S) (g : q.Valid S) : (p.pair q).Valid S := by
  let _ := p.fin
  let _ := q.fin
  let _ := p.de
  let _ := q.de
  let _ := p.amb
  let _ := q.amb
  change (p.inc ⊗ₖ q.inc)ᴴ * (p.inc ⊗ₖ q.inc) = 1 ∧
    (p.loc.pair q.loc).Allows S ((p.inc ⊗ₖ q.inc) * (p.inc ⊗ₖ q.inc)ᴴ)
  rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
    h.1,g.1,Matrix.one_kronecker_one]
  exact ⟨rfl,h.2.pair g.2⟩

theorem Valid.one [d : DecidableEq X] (h : p.Valid S) : (1 : Op X) ∈ p.gates S := by
  let _ := p.fin
  change p.loc.Allows S (expand p.inc 1)
  rw [expand,Matrix.mul_one]
  exact h.2

theorem Valid.mul [f : Fintype X] (h : p.Valid S) {M N : Op X}
    (hm : M ∈ p.gates S) (hn : N ∈ p.gates S) : M * N ∈ p.gates S := by
  rw [Subsingleton.elim f p.fin]
  let _ := p.fin
  let _ := p.amb
  let _ := p.de
  change p.loc.Allows S (expand p.inc (M * N))
  rw [← expand_mul h.1]
  exact Placement.Allows.mul hm hn

theorem adj {M : Op X} (hm : M ∈ p.gates S) (ha : ∀ T ∈ S, OpenCone S A Tᴴ) :
    Mᴴ ∈ p.gates S := by
  let _ := p.fin
  change p.loc.Allows S (expand p.inc Mᴴ)
  rw [← expand_star]
  exact Placement.Allows.adjoint hm ha

theorem tensor {M : Op X} {N : Op Y} (hm : M ∈ p.gates S) (hn : N ∈ q.gates S) :
    M ⊗ₖ N ∈ (p.pair q).gates S := by
  let _ := p.fin
  let _ := q.fin
  change (p.loc.pair q.loc).Allows S (expand (p.inc ⊗ₖ q.inc) (M ⊗ₖ N))
  rw [expand_pair]
  exact Placement.Allows.pair hm hn

theorem Valid.trace [f : Fintype Y] (h : q.Valid S) {M : Op (X × Y)}
    (hm : M ∈ (p.pair q).gates S) : left M ∈ p.gates S := by
  rw [Subsingleton.elim f q.fin]
  let _ := p.fin
  let _ := q.fin
  let _ := q.amb
  let _ := q.de
  change p.loc.Allows S (expand p.inc (left M))
  rw [← left_expand p.inc h.1]
  exact Placement.Allows.left (Q := q.loc) hm

theorem closed {M : Op X} (hm : tab M ∈ cone (tab '' p.gates S)) : M ∈ p.gates S := by
  let _ := p.fin
  let _ := p.amb
  change p.loc.Allows S (expand p.inc M)
  apply p.loc.closed S
  apply cone_substitution (f := fun x => tab (expand p.inc (mat x))) (regular_expand p.inc) _ _ hm
  · intro x _ a
    exact ⟨a,congrArg tab (expand_scalar p.inc (mat x) a)⟩
  · rintro _ ⟨N,hn,rfl⟩
    exact subset_cone _ ⟨expand p.inc N,hn,rfl⟩

end Slot

end Holant.Channel.Register
