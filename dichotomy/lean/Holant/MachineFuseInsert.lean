import Holant.MachineFuseHistory

/-!
# Appending an independent factor

The old label tuple still has an unused entry at the new position.
Swapping this entry with the fresh independent label removes one
constant multiplicity by a common scalar, with no conditioning on
a particular label.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.History
open Matrix Channel Mixing Physical Cook.Directed
open scoped Kronecker
variable {C D X I : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Bundle C} {S : Set (Gate G D)} {h : History S} {P : Placement C D X}
  [Fintype I] [DecidableEq I] {B : I → Type} [∀ i, Fintype (B i)]

def exchange (B : I → Type) (i : I) :
    Equiv.Perm (B i × (∀ j, B j)) where
  toFun z := (z.2 i, Function.update z.2 i z.1)
  invFun z := (z.2 i, Function.update z.2 i z.1)
  left_inv z := by simp
  right_inv z := by simp

theorem independent [Fintype X] (i : I) (M : B i → Op X) (N : (∀ j, B j) → Op X)
    (skip : ∀ x b, N (Function.update x i b) = N x) :
    let A := fun z : B i × (∀ j, B j) => outer (M z.1 * N z.2)
    let A' := fun z : (∀ j, B j) => outer (M (z i) * N z)
    Register.control A A = (Fintype.card (B i) : ℂ) • Register.control A' A' := by
  dsimp only [Register.control]
  rw [← Equiv.sum_comp (exchange B i)]
  simp only [exchange,Equiv.coe_fn_mk,skip,Fintype.sum_prod_type,Finset.sum_const,
    Finset.card_univ,Nat.cast_smul_eq_nsmul]

variable [Fintype X] [DecidableEq X] [DecidableEq D] [Nonempty D]

theorem Copies.insert (H : Physical S) (i : I) [Nonempty (B i)]
    {M : B i → Op X} {N : (∀ j, B j) → Op X}
    (hm : h.Copies P M) (hn : h.Copies P N)
    (skip : ∀ x b, N (Function.update x i b) = N x) :
    h.Copies P (fun z => M (z i) * N z) := by
  have e := Copies.combine H hm hn
  unfold Copies at e
  change h.Has _ (Register.control
    (fun z : B i × (∀ j, B j) => outer (M z.1 * N z.2))
    (fun z : B i × (∀ j, B j) => outer (M z.1 * N z.2))) at e
  rw [independent i M N skip] at e
  have z := e.smul (Fintype.card (B i) : ℂ)⁻¹
  rw [inv_smul_smul₀ (Splitting.card_ne (X := B i))] at z
  exact z

end Holant.Pauli.History
