import Holant.CookBlockSupply

/-!
# Typed open diagrams

The port set of every colour is explicit. In particular a reordering
may act differently on the two sides of a matrix. The same state type
can index several distinct bundles.
-/
set_option autoImplicit false
noncomputable section
namespace Holant.Cook.Directed
variable {C D W X Y : Type} {A B H E : Bundle C}

namespace Bundle

def join (A B : Bundle C) : Bundle C where
  port c := A.port c ⊕ B.port c

def void (C : Type) : Bundle C where
  port _ := Empty

def merge (x : State A D) (y : State B D) : State (A.join B) D :=
  fun c => Sum.elim (x c) (y c)

def separate (A B : Bundle C) (D : Type) : State (A.join B) D ≃ State A D × State B D where
  toFun x := (fun c p => x c (.inl p),fun c p => x c (.inr p))
  invFun t := merge t.1 t.2
  left_inv x := by funext c p; cases p <;> rfl
  right_inv t := by cases t; rfl

abbrev Match (A B : Bundle C) := ∀ c, A.port c ≃ B.port c

def pull (f : Match A B) : State B D ≃ State A D where
  toFun x c p := x c (f c p)
  invFun y c p := y c ((f c).symm p)
  left_inv x := by funext c p; simp
  right_inv y := by funext c p; simp

def relabel (f g : Match A B) (M : Gate A D) : Gate B D :=
  M.submatrix (pull f) (pull g)

def together (M : Gate A D) (N : Gate B D) : Gate (A.join B) D :=
  Matrix.of fun x y =>
    M ((separate A B D x).1) ((separate A B D y).1) *
    N ((separate A B D x).2) ((separate A B D y).2)

variable [Fintype C] [DecidableEq C] [Fintype D]

def close (B : Bundle C) (M : Gate (A.join B) D) : Gate A D :=
  Matrix.of fun x y => ∑ z : State B D, M (merge x z) (merge y z)

theorem close_mul (M N : Gate A D) :
    close A (relabel (A := A.join A) (B := A.join A) (fun _ => Equiv.refl _) (fun c => Equiv.sumComm (A.port c) (A.port c))
      (together M N)) = M*N := by
  ext x y
  rw [Matrix.mul_apply]
  rfl

end Bundle

open Bundle
variable [Fintype C] [DecidableEq C] [Fintype D]

def Shape (S : Set (Gate A D)) (B : Bundle C) (M : Gate B D) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (E : Bundle C), M ∈ blocks B E W S

variable {S : Set (Gate A D)} {M : Gate B D} {N : Gate H D}

theorem Shape.relabel (h : Shape S B M) (f g : Match B H) : Shape S H (relabel f g M) := by
  obtain ⟨W,hW,E,J,hJ,rfl⟩ := h
  let k := fun (p : ∀ c, W × A.port c ≃ E.port c ⊕ B.port c) (a : Match B H) =>
    fun c => (p c).trans (Equiv.sumCongr (Equiv.refl _) (a c))
  let L : Block A H E W (Gate A D) := ⟨J.label,k J.entry f,k J.exit g⟩
  refine ⟨W,hW,E,L,hJ,?_⟩
  have e (p : ∀ c, W × A.port c ≃ E.port c ⊕ B.port c) (a : Match B H)
      (z : State E D) (x : State H D) (w : W) :
      Block.coordinates (k p a) z x w = Block.coordinates p z (pull a x) w := by
    funext c i
    simp only [Block.coordinates,k,Equiv.trans_apply]
    cases p c (w,i) <;> rfl
  ext x y
  simp only [L,relabel,Matrix.submatrix_apply,Block.value,Matrix.of_apply,e]

end Holant.Cook.Directed
