import Holant.ClassicalArray

/-!
# Turning a directed gate into a pure array

One row and one column position per colour suffice. For an actual
available gate the doubled pure array is obtained by independent port
permutations of the gate and its adjoint. Every physical marginal
therefore remains available, even for positions of opposite variance.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed

namespace Input

variable {C D : Type} [DecidableEq C] (A : Bundle C)

abbrev Labels (D : Type) (i : C × Bool) := A.port i.1 → D

def bundle (i : C × Bool) : Bundle C where
  port c := {_p : A.port c // i.1 = c}

def basis (D : Type) (i : C × Bool) : State (bundle A i) D ≃ Labels A D i where
  toFun x p := x i.1 ⟨p,rfl⟩
  invFun y c p := by
    obtain ⟨p,h⟩ := p
    subst c
    exact y p
  left_inv x := by
    funext c p
    obtain ⟨p,h⟩ := p
    subst c
    rfl
  right_inv y := rfl

def position (D : Type) (i : C × Bool) : Placement C D (Labels A D i) where
  bundle := bundle A i
  sign _ _ := i.2
  basis := basis A D i

variable [Fintype C]

def doubled (D : Type) : Bundle.Match (A.join A)
    (Assembly.ports (position A D) Finset.univ) := fun c => {
  toFun := Sum.elim
    (fun x => ⟨⟨(c,false),Finset.mem_univ _⟩,⟨x,rfl⟩⟩)
    (fun x => ⟨⟨(c,true),Finset.mem_univ _⟩,⟨x,rfl⟩⟩)
  invFun p := if p.1.val.2 then .inr p.2.val else .inl p.2.val
  left_inv := by rintro (x|x) <;> rfl
  right_inv := by
    rintro ⟨⟨⟨c',u⟩,_⟩,⟨x,h⟩⟩
    change c' = c at h
    subst c'
    cases u <;> rfl
}

variable {A} {T : Gate A D}

def array (T : Gate A D) (a : Change.Config (Labels A D)) :=
  T (fun c => a (c,false)) (fun c => a (c,true))

def crossed (A : Bundle C) (D : Type) :
    Bundle.Match (A.join A) (Assembly.ports (position A D) Finset.univ) :=
  fun c => (Equiv.sumComm (A.port c) (A.port c)).trans (doubled A D c)

theorem doubled_eq (T : Gate A D) :
    Assembly.array (position A D) (array T) =
      Bundle.relabel (doubled A D) (crossed A D) (Bundle.together T Tᴴ) := by
  ext x y
  rfl

variable [Fintype D] [DecidableEq D] {S : Set (Gate A D)}

theorem available (H : Physical S) (hT : OpenCone S A T) :
    Assembly.Available (position A D) S (array T) := by
  rw [Assembly.Available,doubled_eq]
  exact OpenCone.relabel (hT.together (hT.adjoint H.adjoint)) _ _

theorem generator (H : Physical S) (hT : T ∈ S) :
    Assembly.Available (position A D) S (array T) :=
  available H (one_shape hT).openCone

end Input

end Holant.Pauli

