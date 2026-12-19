import Holant.ClassicalPresentation
import Holant.ClassicalSpread

/-!
# Evaluating the slot transfer

Sending a subset to each of two fresh wires is the corresponding
two-bundle marginal, with an identity on every unused coordinate.
The scalar is the number of choices of the coordinates read twice.
-/

set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

namespace Holant.Pauli

open Matrix Channel
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Slot.Spread

open Change

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

omit [Fintype X] [Fintype Y] in
theorem leave (e : Equiv.Perm X) :
    flipGate e ⊗ₖ (1 : Op Y) = flipGate (e.prodCongr (Equiv.refl Y)) := by
  ext ⟨x,y⟩ ⟨u,v⟩
  simp [flipGate,Matrix.one_apply,ite_and]
  split_ifs <;> rfl

theorem carry_entry (e : Equiv.Perm (X × X)) (he : e.symm = e) (E : Op X)
    (R : Op (X × Y)) (x u : X) (y v : Y) :
    carry (flipGate e) E R (x,y) (u,v) =
    ∑ z, E (e (x,z)).1 (e (u,z)).1 *
      R ((e (x,z)).2,y) ((e (u,z)).2,v) := by
  unfold carry
  rw [left,Matrix.of_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [Matrix.submatrix_apply,leave,flip_mul,mul_flip,Equiv.prodCongr_symm,
    he]
  rfl

omit [Fintype Y] [DecidableEq Y] in
theorem state_entry (p q : Equiv.Perm (X × X)) (hp : p.symm = p) (hq : q.symm = q)
    (R : Op X) (x y u v : X) :
    state (flipGate p) (flipGate q) 1 R (x,y) (u,v) =
    ∑ z, (1 : Op X) (p (x,z)).1 (p (u,z)).1 *
      (R (q ((p (x,z)).2,y)).1 (q ((p (u,z)).2,v)).1 *
       (1 : Op X) (q ((p (x,z)).2,y)).2 (q ((p (u,z)).2,v)).2) := by
  rw [state,carry_entry p hp]
  simp only [flip_mul,mul_flip,hq]
  rfl

variable {I : Type} [Fintype I] [DecidableEq I] {T : I → Type}
  [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] [∀ i, Nonempty (T i)]
  {s : Finset I} {i : I}

omit [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] [∀ i, Nonempty (T i)] in
theorem left_eq {A : Type} (s : Finset I) (R : Bundle T sᶜ A)
    (x u z : Config T) :
    (swap T s (x,z)).1 = (swap T s (u,z)).1 ↔ R.read x = R.read u := by
  rw [R.eq,funext_iff]
  constructor
  · intro h k hk
    simpa [swap,Finset.mem_compl.mp hk] using h k
  intro h k
  by_cases hk : k ∈ s
  · simp [swap,hk]
  simp [swap,hk,h k (Finset.mem_compl.mpr hk)]

omit [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] [∀ i, Nonempty (T i)] in
theorem right_eq {A : Type} (s : Finset I) (R : Bundle T sᶜ A)
    (x u z : Config T) :
    (swap T s (z,x)).2 = (swap T s (z,u)).2 ↔ R.read x = R.read u :=
  left_eq s R x u z

omit [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] in
theorem right_when (ht : i ∉ s) (x u z y v : Config T)
    :
    (swap T s ((swap T {i} (x,z)).2,y)).2 =
        (swap T s ((swap T {i} (u,z)).2,v)).2 ↔
      (Bundle.view T sᶜ).read y = (Bundle.view T sᶜ).read v := by
  have hh : ∀ k ∈ s, (swap T {i} (x,z)).2 k = (swap T {i} (u,z)).2 k := by
    intro k hk
    have hn : k ≠ i := by rintro rfl; exact ht hk
    simp [swap,hn]
  rw [funext_iff,Bundle.eq]
  constructor
  · intro g k hk
    simpa [swap,Finset.mem_compl.mp hk] using g k
  intro g k
  by_cases hk : k ∈ s
  · simpa only [swap,Equiv.coe_fn_mk,ite_eq_left hk] using hh k hk
  simp [swap,hk,g k (Finset.mem_compl.mpr hk)]

def pairEquiv {T : I → Type} [∀ i, Nonempty (T i)] (h : i ∉ s) :=
  ((Bundle.view T s).add i h).split (Bundle.view T (insert i s)ᶜ) rfl

def splitView (T : I → Type) [∀ i, Nonempty (T i)] (s : Finset I) :=
  (Bundle.view T s).split (Bundle.view T sᶜ) rfl

omit [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] in
theorem mixed (h : i ∉ s) (x y z : Config T) :
    pairEquiv (T := T) h (swap T s ((swap T {i} (x,z)).2,y)).1 =
      ((x i,(Bundle.view T s).read y),(Bundle.view T (insert i s)ᶜ).read z) := by
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · change (if i ∈ s then y i else if i ∈ ({i} : Finset I) then x i else z i) = _
    simp [h]
  · funext j
    exact ite_eq_left j.2
  funext j
  have he : j.1 ≠ i ∧ j.1 ∉ s := by
    simpa only [Finset.mem_insert,not_or] using Finset.mem_compl.mp j.2
  change (if j.1 ∈ s then _ else if j.1 ∈ ({i} : Finset I) then _ else _) = _
  rw [ite_eq_right he.2,ite_eq_right (by simpa using he.1)]
  rfl

omit [∀ i, DecidableEq (T i)] in
theorem sum_over (h : i ∉ s) (w : Slice T (insert i s)ᶜ → ℂ) :
    (∑ z : Config T, w ((Bundle.view T (insert i s)ᶜ).read z)) =
      (Fintype.card (T i × Slice T s) : ℂ) * ∑ r, w r := by
  let e := pairEquiv (T := T) h
  refine Eq.trans (e.sum_comp (fun p => w p.2)) ?_
  simp only [Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

def observed (T : I → Type) [∀ i, Nonempty (T i)] (i : I) (s : Finset I) :=
  (separate T i).prodCongr (splitView T s)

theorem transfer (h : i ∉ s) (v : Config T → ℂ) :
    state (flipGate (swap T {i})) (flipGate (swap T s)) 1 (vecMulVec v (star v)) =
      (Fintype.card (T i × Slice T s) : ℂ) •
       (padded (rest T i) (Slice T sᶜ) (reduced v ((Bundle.view T s).add i h))).submatrix
         (observed T i s) (observed T i s) := by
  let q := pairEquiv (T := T) h
  ext ⟨x,y⟩ ⟨u,w⟩
  let g (r : Slice T (insert i s)ᶜ) :=
    v (q.symm ((x i,(Bundle.view T s).read y),r)) *
      star (v (q.symm ((u i,(Bundle.view T s).read w),r)))
  let a := (Bundle.view T ({i}ᶜ)).read
  let b := (Bundle.view T sᶜ).read
  let b' := (Bundle.view T s).read
  have he (x y z : Config T) :
      (swap T s ((swap T {i} (x,z)).2,y)).1 =
        q.symm ((x i,b' y),(Bundle.view T (insert i s)ᶜ).read z) :=
    q.eq_symm_apply.mpr (mixed h x y z)
  rw [state_entry _ _ rfl rfl,Matrix.smul_apply,Matrix.submatrix_apply,smul_eq_mul]
  change _ = _ * padded _ _ _ ((x i,a x),(b' y,b y)) ((u i,a u),(b' w,b w))
  rw [padded_apply,reduced_entry _ _ (Bundle.view T (insert i s)ᶜ) rfl,← mul_assoc]
  change _ = ((Fintype.card (T i × Slice T s) : ℂ) * ∑ r, g r) *
    ((1 : Op (rest T i)) (a x) (a u) * (1 : Op (Slice T sᶜ)) (b y) (b w))
  rw [← sum_over h,Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [Matrix.one_apply,left_eq {i} (Bundle.view T {i}ᶜ),right_when h,he,
    Matrix.vecMulVec_apply,Pi.star_apply,g,a,b,b']
  ring

end Slot.Spread

end Holant.Pauli

