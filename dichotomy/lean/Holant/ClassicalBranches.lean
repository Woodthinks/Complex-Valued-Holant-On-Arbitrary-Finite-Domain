import Holant.ClassicalCartesian

/-!
# All local branch marginals

Every projection of an available local array to a tuple of physical
blocks can be tested by keeping the tuple as a joint classical wire.
No conditioning on global solutions is used.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker

namespace Conditional

open Change Assembly

variable {A X Y Z L : Type} [Fintype L] [Fintype Y]

theorem control_move (F : L → Op A) (W : L → Op Z) (e : X ≃ Z) :
    (Register.control F W).submatrix ((Equiv.refl A).prodCongr e) ((Equiv.refl A).prodCongr e) =
      Register.control F (fun i => (W i).submatrix e e) := by
  ext ⟨a,x⟩ ⟨b,y⟩
  simp only [Register.control,Matrix.sum_apply,Matrix.submatrix_apply,Matrix.kronecker_apply,
    Equiv.prodCongr_apply,Prod.map_apply,Equiv.refl_apply]

theorem control_left (F : L → Op A) (W : L → Op (X × Y)) :
    Channel.left ((Register.control F W).submatrix (Equiv.prodAssoc A X Y)
      (Equiv.prodAssoc A X Y)) = Register.control F (fun i => Channel.left (W i)) := by
  ext ⟨a,x⟩ ⟨b,u⟩
  simp only [Register.control,Channel.left,Matrix.of_apply,Matrix.submatrix_apply,
    Equiv.prodAssoc_apply,Matrix.sum_apply,Matrix.kronecker_apply,Finset.mul_sum]
  rw [Finset.sum_comm]

variable {I C D : Type} [Fintype I] [DecidableEq I] {B J : I → Type}
  [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)] [∀ i, Fintype (J i)]
  [Fintype C] [DecidableEq C] [Fintype D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  {P : ∀ i, Placement C D (B i)} {Q : Placement C D X} {R : Placement C D A}
  {s : Finset I} {M : Change.Bundle B s X}
  {E : ∀ i, J i → Op (B i)}

def Branches (P : ∀ i, Placement C D (B i)) (S : Set (Gate G D))
    (R : Placement C D A) (F : L → Op A) (f : L → Config B → ℂ) :=
  (R.pair (arena P)).Allows S (Register.control F (fun i => vecMulVec (f i) (star (f i))))

theorem Branches.marginal {F : L → Op A} {f : L → Config B → ℂ}
    (hf : Branches P S R F f) (H : Layout P M Q) :
    (R.pair Q).Allows S (Register.control F (fun i => reduced (f i) M)) := by
  let N := Change.Bundle.view B sᶜ
  let e := M.split N rfl
  have ht := ((same R).parallel (H.split_order (view P _)).inverse).move hf
  rw [control_move] at ht
  have hz := ((assoc R Q (space P sᶜ)).move ht).left
  rw [control_left] at hz
  have he (i : L) : Channel.left ((vecMulVec (f i) (star (f i))).submatrix e.symm e.symm) =
      reduced (f i) M := by
    ext x y
    rw [reduced_entry _ M N rfl]
    rfl
  change (R.pair Q).Allows S
    (Register.control F (fun i => Channel.left ((vecMulVec (f i) (star (f i))).submatrix e.symm e.symm))) at hz
  simp only [he] at hz
  exact hz

variable [DecidableEq D] [Nonempty D] [∀ i, DecidableEq (B i)] [∀ i, DecidableEq (J i)]

def project (E : ∀ i, J i → Op (B i)) (v : Config B → ℂ) (a : Config J) :=
  family E a *ᵥ v

omit [∀ i, DecidableEq (J i)] in
theorem projected (H : Physical S) (h : ∀ i, Sectors (E i))
    (hg : ∀ i, ((P i).pair (P i)).Allows S (Register.control (E i) (E i)))
    {v : Config B → ℂ} (hv : Available P S v) :
    Branches P S (arena P) (family E) (project E v) := conditioned H h hg hv

theorem local_full (H : Physical S) {K : Op X} [Fintype X] [DecidableEq X]
    {J' : Type} [Fintype J'] {G' : J' → Op X} (ht : Finest S Q K G')
    (h : ∀ i, Sectors (E i))
    (hg : ∀ i, ((P i).pair (P i)).Allows S (Register.control (E i) (E i)))
    {v : Config B → ℂ} (hv : Available P S v) (L : Layout P M Q)
    (hc : Covers K (fun a => reduced (project E v a) M))
    (parent : Config J → J')
    (hp : ∀ a, G' (parent a) * reduced (project E v a) M = reduced (project E v a) M)
    (a : Config J) (ha : reduced (project E v a) M ≠ 0) :
    powerAt (reduced_psd (project E v a) M) 0 = G' (parent a) :=
  ht.full H (family_sectors h) (fun x => reduced_psd (project E v x) M)
    ((projected H h hg hv).marginal L) hc parent hp a ha

end Conditional

end Holant.Pauli

