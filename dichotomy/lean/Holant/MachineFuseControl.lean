import Holant.MachineFuse

/-!
# Controlled matrix multiplication in a typed return cone

A single trace realizes the fusion of the two right-hand matrix
positions of a controlled array. Applying it on both halves recovers
line equality for products of the independent virtual labels.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Link
open Matrix Channel Mixing Triangle
open scoped Kronecker

variable {X Y I J : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype I] [Fintype J]

def arrange (Y X : Type) :=
  (Equiv.prodAssoc Y (X × X) (X × X)).trans
    ((Equiv.refl Y).prodCongr (swap X))

theorem apply_control (E : I → Op Y) (F : I → Op ((X × X) × (X × X))) :
    left ((Register.control E F).submatrix (arrange Y X) (arrange Y X) *
      ((1 : Op (Y × (X × X))) ⊗ₖ wire X)) =
      Register.control E (fuse ∘ F) := by
  ext ⟨y,x⟩ ⟨u,v⟩
  rw [close_entry]
  simp only [Register.control,Matrix.sum_apply,Matrix.kronecker_apply,Matrix.submatrix_apply,
    Function.comp_apply,fuse_entry,Finset.mul_sum]
  conv_lhs => enter [2,i]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  rfl

variable {ι : Type} {β : ι → Type} {Γ : TypedReturns β}
  {a b : Tag β X} {c : Tag β Y}

theorem contract (hw : wire X ∈ Γ.gates (a.pair b))
    {E : I → Op Y} {F : I → Op ((X × X) × (X × X))}
    (he : Register.control E F ∈ Γ.gates (c.pair ((a.pair b).pair (a.pair b)))) :
    Register.control E (fuse ∘ F) ∈ Γ.gates (c.pair (a.pair b)) := by
  rw [← apply_control]
  exact Γ.trace _ (Γ.mul _ (Γ.order
    (.seq (.assoc _ _ _) (.parallel (.same _) (swap_layout a b))) _ he) _
    (Γ.pair _ Γ.one _ hw))

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
theorem interchange {E : I → Op X} {F : I → Op Y}
    (he : Register.control E F ∈ Γ.gates (a.pair c)) :
    Register.control F E ∈ Γ.gates (c.pair a) := by
  have t := Γ.order (.swap c a) _ he
  have eq : Register.control F E = (Register.control E F).submatrix
      (Equiv.prodComm Y X) (Equiv.prodComm Y X) := by
    ext ⟨x,y⟩ ⟨u,v⟩
    change _ = Register.control E F (y,x) (v,u)
    simp only [Register.control,Matrix.sum_apply,Matrix.kronecker_apply,mul_comm]
  rwa [eq]

theorem combine (hw : wire X ∈ Γ.gates (a.pair b))
    {E : I → Op (X × X)} {F : J → Op (X × X)}
    (he : Register.control E E ∈ Γ.gates ((a.pair b).pair (a.pair b)))
    (hf : Register.control F F ∈ Γ.gates ((a.pair b).pair (a.pair b))) :
    Register.control (fuse ∘ together E F) (fuse ∘ together E F) ∈
      Γ.gates ((a.pair b).pair (a.pair b)) :=
  contract hw (interchange (contract hw (pair_control he hf)))

end Holant.Pauli.Link
