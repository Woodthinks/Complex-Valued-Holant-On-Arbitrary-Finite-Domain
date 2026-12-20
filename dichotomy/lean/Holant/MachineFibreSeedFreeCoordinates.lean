import Holant.MachineFibreSeedFree
import Holant.MachinePureBond

/-! Reading all physical bonds on a padded product of finite coordinate alphabets. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart.Seed
open scoped Classical

private theorem ready_free_transport {I U : Type} [Fintype I] [DecidableEq I]
    {C : I → Type} [∀ j,Fintype (C j)] [∀ j,Nonempty (C j)]
    {D : U → Type} [∀ k,Fintype (D k)] [∀ k,Nonempty (D k)]
    {f : Pauli.Change.Config C → ℂ} (R : Pauli.Change.Ready f)
    (number : I → U) (inj : Function.Injective number)
    (letter : ∀ j,C j ≃ D (number j))
    (padding : ∀ k,(∀ i,number i ≠ k) → Subsingleton (D k))
    (read : ∀ k l : U,k ≠ l → (D k ≃ D l) → Prop)
    (away : ∀ k l h a,read k l h a → Fintype.card (D k) ≠ 1)
    (correct : ∀ i j,i ≠ j → ∀ h a,read (number i) (number j) h a ↔ R.Bond i j)
    (i : I) :
    (∀ k h a,¬ read (number i) k h a) ↔ R.Free i :=
  free_transport number inj padding R.Bond read (fun _ _ c => c.2.1.symm)
    (fun u w h => (Fintype.card_congr (letter u)).symm.trans (h.same.symm.trans (Fintype.card_congr (letter w))))
    away correct i

theorem free_by_coordinates {I U : Type} [Fintype I] [DecidableEq I]
    {C : I → Type} [∀ j,Fintype (C j)] [∀ j,Nonempty (C j)]
    {D : U → Type} [∀ k,Fintype (D k)] [∀ k,Nonempty (D k)]
    (number : I → U) (inj : Function.Injective number) (letter : ∀ i,C i ≃ D (number i))
    (word : Pauli.Change.Config C ≃ (∀ k,D k))
    (coords : ∀ z i,word z (number i) = letter i (z i))
    (whole : ∀ i j (x y : Pauli.Change.Config C),(∀ k,k ≠ i → k ≠ j → x k = y k) →
      ∀ k,k ≠ number i → k ≠ number j → word x k = word y k)
    (padding : ∀ k,(∀ i,number i ≠ k) → Subsingleton (D k))
    (read : ∀ k l : U,k ≠ l → (D k ≃ D l) → Prop)
    (away : ∀ k l h a,read k l h a → Fintype.card (D k) ≠ 1)
    {B : Type} {data : B → Pauli.Change.Config C → ℂ}
    (ready : ∀ b,Pauli.Change.Ready (data b))
    (correct : ∀ i j,i ≠ j → ∀ u w (ne : u ≠ w)
      (first : C i ≃ D u) (second : C j ≃ D w),
      (∀ z,word z u = first (z i)) → (∀ z,word z w = second (z j)) →
      (∀ x y : Pauli.Change.Config C,(∀ k,k ≠ i → k ≠ j → x k = y k) →
        ∀ k,k ≠ u → k ≠ w → word x k = word y k) →
      ∀ align b,read u w ne align ↔ (ready b).Bond i j)
    (b : B) (i : I) :
    (∀ k h a,¬ read (number i) k h a) ↔ (ready b).Free i :=
  ready_free_transport (ready b) number inj letter padding read away
    (fun u w ne other align => correct u w ne (number u) (number w) other (letter u) (letter w)
      (fun x => coords x u) (fun x => coords x w) (whole u w) align b) i

end Holant.Oracle.Chart.Seed
