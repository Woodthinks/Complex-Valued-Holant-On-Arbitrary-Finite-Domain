import Holant.BinaryFactors
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Sum
import Mathlib.Data.Fintype.EquivFin

/-! Complete a partition with parts of size at most two to a matching.
The two-element fibres keep their labels. The unpaired positions are
even in number and can be paired in any order. -/
set_option autoImplicit false
noncomputable section
namespace Holant.BinaryFactors
open Structure
open scoped Classical

variable {A J : Type} [Fintype A] (p : A → J)

private abbrev fullPair (j : J) : Prop := Fintype.card {a // p a = j} = 2
private abbrev PairLabel := {j // fullPair p j}
private abbrev Paired := {a // fullPair p (p a)}
private abbrev Loose := {a // ¬ fullPair p (p a)}

private def tag (a : Paired p) : PairLabel p := ⟨p a.val,a.property⟩

private def members (j : PairLabel p) : {a // tag p a = j} ≃ {a // p a = j.val} where
  toFun a := ⟨a.val.val,congrArg Subtype.val a.property⟩
  invFun b := ⟨⟨b.val,by rw [b.property]; exact j.property⟩,Subtype.ext b.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def pairBit (j : PairLabel p) : {a // tag p a = j} ≃ Bool :=
  (members p j).trans (Fintype.equivOfCardEq (by rw [Fintype.card_bool]; exact j.property))

private def pairs : Paired p ≃ PairLabel p × Bool :=
  (Equiv.sigmaFiberEquiv (tag p)).symm.trans
    ((Equiv.sigmaCongrRight (pairBit p)).trans (Equiv.sigmaEquivProd _ _))

private def separate : A ≃ (PairLabel p × Bool) ⊕ Loose p :=
  (Equiv.sumCompl (fun a => fullPair p (p a))).symm.trans
    (Equiv.sumCongr (pairs p) (Equiv.refl _))

/-- Pair indices for an even set of positions. The first projection is
constant on every original fibre. -/
theorem Short.complete {n : ℕ} {p : Fin n → J} [Fintype J] (hp : Short p) (he : Even n) :
    ∃ e : Fin n ≃ Fin (n / 2) × Bool, ∀ a b, p a = p b → (e a).1 = (e b).1 := by
  have size := Fintype.card_congr (separate p)
  rw [Fintype.card_fin,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool] at size
  obtain ⟨r,hr⟩ := he
  let k := Fintype.card (Loose p) / 2
  let extra : Loose p ≃ Fin k × Bool := Fintype.equivOfCardEq (by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    unfold k
    omega)
  let number : PairLabel p ⊕ Fin k ≃ Fin (n / 2) := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
    unfold k
    omega)
  let e := (separate p).trans ((Equiv.sumCongr (Equiv.refl _) extra).trans
    ((Equiv.sumProdDistrib (PairLabel p) (Fin k) Bool).symm.trans
      (number.prodCongr (Equiv.refl Bool))))
  have label (a : Fin n) (h : fullPair p (p a)) :
      (e a).1 = number (.inl ⟨p a,h⟩) := by
    simp only [e,separate,Equiv.trans_apply,
      Equiv.sumCompl_symm_apply_of_pos (p := fun a => fullPair p (p a)) (a := a) h]
    rfl
  refine ⟨e,fun a b hab => ?_⟩
  by_cases ha : fullPair p (p a)
  · have hb : fullPair p (p b) := by rw [← hab]; exact ha
    rw [label a ha,label b hb]
    exact congrArg number (congrArg Sum.inl (Subtype.ext hab))
  · have one : Fintype.card {x // p x = p a} ≤ 1 := by
      have bound := hp (p a)
      unfold fullPair at ha
      omega
    have same := Fintype.card_le_one_iff.mp one ⟨a,rfl⟩ ⟨b,hab.symm⟩
    rw [show a = b from congrArg Subtype.val same]

theorem block_size_of_equiv {n k : ℕ} (e : Fin n ≃ Fin k × Bool) (j : Fin k) :
    (block (fun i => (e i).1) j).card = 2 := by
  let f : {i // (e i).1 = j} ≃ Bool :=
    { toFun i := (e i.val).2
      invFun b := ⟨e.symm (j,b),by simp⟩
      left_inv i := by
        apply Subtype.ext
        change e.symm (j,(e i.val).2) = i.val
        exact (congrArg (fun l => e.symm (l,(e i.val).2)) i.property.symm).trans
          (e.symm_apply_apply i.val)
      right_inv b := by simp }
  simpa only [block,Fintype.card_subtype,Fintype.card_bool] using Fintype.card_congr f

end Holant.BinaryFactors
