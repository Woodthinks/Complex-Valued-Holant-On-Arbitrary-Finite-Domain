import Holant.ClassicalSpreadThree
import Holant.ClassicalHilbertGram
import Holant.ClassicalUniformPrefixWindow

/-!
# Coordinates of the simultaneous window

The untouched coordinates of the old wire form the marginal sum.
The three unused factors of the fresh wires carry identity operators.
-/

set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section

namespace Holant.Pauli

open Matrix Channel
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Slot.Spread.Prefix

open Mixing Change

variable {I : Type} [Fintype I] [DecidableEq I] {T : I → Type}
  [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] [∀ i, Nonempty (T i)]
  {f : Config T → ℂ} {h : Ready f} {j : I} (W : PrefixWindow h j)

abbrev restView := Bundle.view T (insert j (insert W.i W.s))ᶜ

def capture := W.three.split (restView W) rfl

def incoming (x y t : Config T) :=
  (swap T W.s (y,(swap T {j} (x,t)).2)).2

def picked (x y z t : Config T) :=
  (swap T {W.i} (incoming W x y t,z)).1

omit [∀ i, DecidableEq (T i)] in
theorem selected (x y z t : Config T) :
    capture W (picked W x y z t) =
      (((x j,(Bundle.view T W.s).read y),z W.i),(restView W).read t) := by
  have h1 : j ∉ ({W.i} : Finset I) := by simp [W.ne.symm]
  refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) ?_) ?_
  · change (if j ∈ ({W.i} : Finset I) then z j else
      if j ∈ W.s then y j else if j ∈ ({j} : Finset I) then x j else t j) = _
    simp [h1,W.outside]
  · funext k
    have hk : k.val ∉ ({W.i} : Finset I) := by
      simp only [Finset.mem_singleton]
      exact fun he => W.fresh (he ▸ k.property)
    change (if k.val ∈ ({W.i} : Finset I) then _ else
      if k.val ∈ W.s then _ else _) = _
    rw [ite_eq_right hk,ite_eq_left k.property]
    rfl
  · change (if W.i ∈ ({W.i} : Finset I) then _ else _) = _
    rw [ite_eq_left (Finset.mem_singleton_self _)]
  funext k
  have hk : k.val ≠ j ∧ k.val ≠ W.i ∧ k.val ∉ W.s := by
    simpa only [Finset.mem_insert,not_or] using Finset.mem_compl.mp k.property
  change (if k.val ∈ ({W.i} : Finset I) then _ else if k.val ∈ W.s then _ else
    if k.val ∈ ({j} : Finset I) then _ else _) = _
  simp [hk.1,hk.2.1,hk.2.2]
  rfl

omit [∀ i, DecidableEq (T i)] in
theorem neighbour (x y z u v w t : Config T) :
    (swap T {W.i} (incoming W x y t,z)).2 = (swap T {W.i} (incoming W u v t,w)).2 ↔
      (Bundle.view T {W.i}ᶜ).read z = (Bundle.view T {W.i}ᶜ).read w := by
  have hc (x y : Config T) : incoming W x y t W.i = t W.i := by
    simp [incoming,swap,W.fresh,W.ne]
  rw [funext_iff,Bundle.eq]
  constructor
  · intro g k hk
    have hn : k ≠ W.i := by simpa using Finset.mem_compl.mp hk
    simpa [swap,hn] using g k
  intro g k
  by_cases hk : k = W.i
  · subst k
    simp [swap,hc]
  simp [swap,hk,g k (by simpa using hk)]

omit [∀ i, DecidableEq (T i)] in
theorem total (w : Slice T (insert j (insert W.i W.s))ᶜ → ℂ) :
    (∑ t : Config T, w ((restView W).read t)) =
      (Fintype.card ((T j × Slice T W.s) × T W.i) : ℂ) * ∑ r, w r := by
  refine Eq.trans ((capture W).sum_comp (fun p => w p.2)) ?_
  simp only [Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

def inspected :=
  ((observed T j W.s).trans (weave _ _ _ _)).prodCongr (separate T W.i)

theorem three_transfer :
    triple (flipGate (swap T {j})) (flipGate (swap T W.s)) (flipGate (swap T {W.i}))
      1 (vecMulVec f (star f)) =
    (Fintype.card ((T j × Slice T W.s) × T W.i) : ℂ) •
      (padded (rest T j × Slice T W.sᶜ) (rest T W.i) W.density).submatrix
        (inspected W) (inspected W) := by
  let q := capture W
  ext ⟨⟨x,y⟩,z⟩ ⟨⟨u,v⟩,w⟩
  let g (r : Slice T (insert j (insert W.i W.s))ᶜ) :=
    f (q.symm (((x j,(Bundle.view T W.s).read y),z W.i),r)) *
      star (f (q.symm (((u j,(Bundle.view T W.s).read v),w W.i),r)))
  let a := (Bundle.view T {j}ᶜ).read
  let b := (Bundle.view T W.sᶜ).read
  let c := (Bundle.view T {W.i}ᶜ).read
  let d := (Bundle.view T W.s).read
  have he (x y z t : Config T) :
      (swap T {W.i} (incoming W x y t,z)).1 =
        q.symm (((x j,d y),z W.i),(restView W).read t) := q.eq_symm_apply.mpr (selected W x y z t)
  rw [triple_entry _ _ _ rfl rfl rfl,Matrix.smul_apply,Matrix.submatrix_apply,smul_eq_mul]
  change _ = _ * padded _ _ _ (((x j,d y),(a x,b y)),(z W.i,c z))
    (((u j,d v),(a u,b v)),(w W.i,c w))
  rw [padded_apply,PrefixWindow.density,reduced_entry _ _ (restView W) rfl,← mul_assoc]
  change _ = ((Fintype.card ((T j × Slice T W.s) × T W.i) : ℂ) * ∑ r, g r) *
    ((1 : Op (rest T j × Slice T W.sᶜ)) (a x,b y) (a u,b v) * (1 : Op (rest T W.i)) (c z) (c w))
  rw [← total W,Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hf := right_when W.outside x u t y v
  change (swap T W.s (y,(swap T {j} (x,t)).2)).1 = (swap T W.s (v,(swap T {j} (u,t)).2)).1 ↔
    _ at hf
  have hg := neighbour W x y z u v w t
  unfold incoming at he hg
  have pair_eq (p q : Prop) [Decidable p] [Decidable q] :
      (if p ∧ q then (1 : ℂ) else 0) = (if p then 1 else 0) * (if q then 1 else 0) := by
    by_cases hp : p <;> by_cases hq : q <;> simp [hp,hq]
  simp only [Prod.mk.injEq,pair_eq,Matrix.one_apply,
    left_eq {j} (Bundle.view T {j}ᶜ),hf,hg,he,Matrix.vecMulVec_apply,Pi.star_apply,g,a,b,c,d]
  ring

variable {X : Type} [Fintype X] [DecidableEq X]

omit [Fintype X] [DecidableEq X] in
theorem chart_transfer (U : Matrix X (Config T) ℂ) :
    expand ((U ⊗ₖ U) ⊗ₖ U)
      (triple (flipGate (swap T {j})) (flipGate (swap T W.s)) (flipGate (swap T {W.i}))
        1 (vecMulVec f (star f))) =
    (Fintype.card ((T j × Slice T W.s) × T W.i) : ℂ) •
      Hilbert.present (Hilbert.joint (Slot.chart U j) (rightView U W.s))
        (Slot.chart U W.i) W.density := by
  let R := padded (rest T j × Slice T W.sᶜ) (rest T W.i) W.density
  have he := reorder ((U ⊗ₖ U) ⊗ₖ U) (R.submatrix (inspected W) (inspected W))
    (Equiv.refl _) (inspected W).symm
  rw [Matrix.submatrix_submatrix,Equiv.self_comp_symm,Matrix.submatrix_id_id] at he
  rw [three_transfer,expand_scalar]
  exact congrArg ((Fintype.card ((T j × Slice T W.s) × T W.i) : ℂ) • ·) he

end Slot.Spread.Prefix

end Holant.Pauli
