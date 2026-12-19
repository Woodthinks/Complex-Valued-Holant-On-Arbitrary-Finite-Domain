import Holant.ChannelFlagRetainedRotate
import Holant.MachineRegisterSlice

/-!
# Holding the discarded slots fixed

The mark on each retained slot is constant. A fibre over all marks
therefore splits into free coordinates on retained slots and marked
coordinates on their complement.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Holant.Pauli.Change.Ready.Retained
open Matrix Channel Bundle
open scoped Classical

variable {I D : Type} [DecidableEq I] {X : I → Type} {s : Finset I}
    {u : ∀ i, X i → D} {l : I → D}
    (hs : ∀ i : s, ∀ z, u i.val z = l i.val)

abbrev Others (s : Finset I) (u : ∀ i, X i → D) (l : I → D) :=
  ∀ i : {j // j ∉ s}, {z : X i.val // u i.val z = l i.val}

def partition (hs : ∀ i : s, ∀ z, u i.val z = l i.val) :
    (Others s u l × Slice X s) ≃ (∀ i, {z : X i // u i z = l i}) :=
  (Equiv.prodComm _ _).trans
    ((Equiv.prodCongr (Equiv.piCongrRight fun i : s =>
      (Equiv.subtypeUnivEquiv (hs i)).symm) (Equiv.refl _)).trans
        (Equiv.piEquivPiSubtypeProd (fun i => i ∈ s) (fun i => {z : X i // u i z = l i})).symm)

def atRow (hs : ∀ i : s, ∀ z, u i.val z = l i.val)
    (y : Others s u l) (x : Slice X s) : Config X :=
  fun i => (partition hs (y,x) i).val

theorem at_member (y : Others s u l) (x : Slice X s) (i : I) (hi : i ∈ s) :
    atRow hs y x i = x ⟨i,hi⟩ := by
  simp [atRow,partition,hi]

theorem at_other (y : Others s u l) (x : Slice X s) (i : I) (hi : i ∉ s) :
    atRow hs y x i = (y ⟨i,hi⟩).val := by
  simp [atRow,partition,hi]

variable [Fintype I] [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, DecidableEq (X i)]
    {f : Config X → ℂ} {c : ℂ} {h : Ready (c • f)} (r : h.Retained s)
    (Q : h.Family) (z : Config X) (hz : (c • f) z ≠ 0)
    (F : ∀ i, Op (X i))

include hz in
theorem primary (y : Others s u l) :
    ∃ a : ℂ, (fun x => (kron F *ᵥ f) (atRow hs y x)) =
      a • (sliceFrame s F *ᵥ r.registered Q z) := by
  let b := ∏ p : h.LeftOut s, moved Q F p.val (y ⟨p.val.val.1,p.property⟩).val
    (y ⟨p.val.val.2,fun hc => p.property ((r.pairs p.val).mpr hc)⟩).val
  refine ⟨c⁻¹ * b,?_⟩
  funext x
  rw [r.rotated_smul Q z hz F,Pi.smul_apply,smul_eq_mul]
  have e : (fun i : s => atRow hs y x i.val) = x := funext fun i => at_member hs y x _ i.property
  rw [e,mul_right_comm]
  apply congrArg (· * _)
  apply congrArg (c⁻¹ * ·)
  exact Finset.prod_congr rfl fun p _ => by
    rw [at_other hs y x _ p.property,at_other hs y x _ (fun hc => p.property ((r.pairs p.val).mpr hc))]

include hz in
theorem dual (y : Others s u l) :
    ∃ a : ℂ, (fun x => star ((kron F *ᵥ f) (atRow hs y x))) =
      a • ((r.mass Q • star (r.registered Q z)) ᵥ* sliceFrame s (fun i => (F i)ᴴ)) := by
  obtain ⟨a,ha⟩ := r.primary hs Q z hz F y
  have hn : r.mass Q ≠ 0 := by
    intro he
    have ht := r.norm Q hz
    rw [he,zero_smul,zero_dotProduct] at ht
    exact zero_ne_one ht
  refine ⟨star a * (r.mass Q)⁻¹,?_⟩
  have e := congrArg star ha
  rw [star_smul,Matrix.star_mulVec,sliceFrame,kron_star] at e
  rw [Matrix.smul_vecMul,smul_smul,mul_assoc,inv_mul_cancel₀ hn,mul_one]
  exact e

end Holant.Pauli.Change.Ready.Retained
