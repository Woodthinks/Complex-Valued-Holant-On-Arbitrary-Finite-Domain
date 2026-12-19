import Holant.ClassicalProgress

/-!
# Pure pairs at terminal positions

The rank-one criterion factors the original ket, including its phase.
Its two-position coefficient matrix is square and invertible after
aligning alphabets. This is the alternative to automatic registration.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder

namespace Change

open Bundle

variable {X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z]

omit [Fintype X] in
theorem rank_factor (R : Matrix X Y ℂ) (h : R.rank = 1) :
    ∃ (u : X → ℂ) (v : Y → ℂ), ∀ x y, R x y = u x * v y := by
  classical
  rw [Matrix.rank,finrank_eq_one_iff'] at h
  obtain ⟨u,_,hu⟩ := h
  choose v hv using fun y : Y => hu ⟨_,LinearMap.mem_range_self R.mulVecLin (Pi.single y 1)⟩
  refine ⟨u.val,v,fun x y => ?_⟩
  have hx := congrFun (congrArg Subtype.val (hv y)) x
  change v y * u.val x = (R *ᵥ Pi.single y 1) x at hx
  rw [Matrix.mulVec_single_one,Matrix.col_apply] at hx
  exact hx.symm.trans (mul_comm _ _)

omit [Fintype X] [Fintype Y] in
theorem scalar_outer (R : Matrix (X × Y) Z ℂ) (W : Matrix X Y ℂ) (v : Z → ℂ)
    (h : ∀ x y z, R (x,y) z = W x y * v z) :
    R * Rᴴ = (∑ z, v z * star (v z)) •
        vecMulVec (fun p => W p.1 p.2) (star (fun p => W p.1 p.2)) := by
  ext ⟨x,y⟩ ⟨u,w⟩
  rw [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro z _
  simp only [Matrix.conjTranspose_apply,h,Matrix.vecMulVec_apply,Pi.star_apply,star_mul]
  ring

omit [Fintype X] in
theorem left_outer (W : Matrix X Y ℂ) (c : ℂ) :
    left (c • vecMulVec (fun p => W p.1 p.2) (star (fun p => W p.1 p.2))) =
      c • (W * Wᴴ) := by
  ext x y
  simp only [left,Matrix.of_apply,Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,
    Matrix.vecMulVec_apply,Pi.star_apply,Matrix.conjTranspose_apply]

theorem full_square (W : Matrix X Y ℂ) (e : X ≃ Y) [DecidableEq X]
    (h : W.rank = Fintype.card X) : IsUnit (W.submatrix (Equiv.refl X) e) := by
  apply Matrix.mulVec_surjective_iff_isUnit.mp
  apply (LinearMap.range_eq_top (f := (W.submatrix (Equiv.refl X) e).mulVecLin)).mp
  apply Submodule.eq_top_of_finrank_eq
  rw [Module.finrank_fintype_fun_eq_card]
  exact (Matrix.rank_submatrix W _ _).trans h

variable [Fintype I] [DecidableEq I] {D : I → Type}
  [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)] [∀ i, DecidableEq (D i)]
  {f : Config D → ℂ} {i j : I}

structure Paired (f : Config D → ℂ) (i j : I) where
  distinct : i ≠ j
  align : D i ≃ D j
  W : Matrix (D i) (D j) ℂ
  inv : IsUnit (W.submatrix (Equiv.refl _) align)
  v : Slice D ({i,j}ᶜ) → ℂ
  value : ∀ a, f a = W (a i) (a j) * v ((view D ({i,j}ᶜ)).read a)
  mass : (∑ z, v z * star (v z)) ≠ 0

theorem Ready.paired (h : Ready f) (hd : 1 < h.ranks.dim j) (hne : i ≠ j)
    (hr : h.ranks.rank {i,j} = 1) : Nonempty (Paired f i j) := by
  have hm : h.ranks.dim i = h.ranks.dim j := by
    rcases h.ranks.pair hd hne with he|he
    · have hh := h.ranks.grows hd he
      rw [Finset.pair_comm,hr] at hh
      exact ((h.ranks.positive _).not_ge (Nat.lt_one_iff.mp hh).le).elim
    exact he.1
  let A := (one D j).add i (by simp [hne])
  let B := view D ({i,j}ᶜ)
  let R := unfoldAt f A B rfl
  have hrr : R.rank = 1 := by
    rw [h.pos A,reduced_eq f A B rfl,Matrix.rank_self_mul_conjTranspose] at hr
    exact hr
  obtain ⟨u,v,hu⟩ := rank_factor R hrr
  let W : Matrix (D i) (D j) ℂ := Matrix.of fun x y => u (x,y)
  have hv : reduced f A = (∑ z, v z * star (v z)) •
      vecMulVec (fun p => W p.1 p.2) (star (fun p => W p.1 p.2)) := by
    rw [reduced_eq f A B rfl]
    exact scalar_outer R W v (fun x y z => hu (x,y) z)
  have hl : left (reduced f A) = reduced f (one D i) := first _ _
  rw [hv,left_outer] at hl
  have hc : (∑ z, v z * star (v z)) ≠ 0 := by
    intro hz
    have ht := reduced_trace f A h.normalized
    rw [hv,hz,zero_smul,Matrix.trace_zero] at ht
    exact zero_ne_one ht
  have hw : W.rank = Fintype.card (D i) := by
    have ht := Matrix.rank_of_isUnit _ (h.full i).isUnit
    rw [← hl,Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hc),
      Matrix.rank_self_mul_conjTranspose] at ht
    exact ht
  let e : D i ≃ D j := Fintype.equivOfCardEq hm
  refine ⟨⟨hne,e,W,full_square W e hw,v,?_,hc⟩⟩
  intro a
  have hh := hu (A.read a) (B.read a)
  change f ((A.split B rfl).symm ((A.split B rfl) a)) = _ at hh
  rw [Equiv.symm_apply_apply] at hh
  exact hh

theorem Paired.gate {C K : Type} [Fintype C] [DecidableEq C] [Fintype K]
    {P : ∀ i, Placement C K (D i)}
    {A : Cook.Directed.Bundle C} {S : Set (Gate A K)}
    (Q : Paired f i j) (hf : Assembly.Available P S f) :
    ((P i).pair (P j)).Allows S
      (vecMulVec (fun p => Q.W p.1 p.2) (star (fun p => Q.W p.1 p.2))) := by
  let M := (one D j).add i (by simp [Q.distinct])
  let N := view D ({i,j}ᶜ)
  let L : Assembly.Layout P M ((P i).pair (P j)) :=
    (Assembly.single P i).pair (Assembly.single P j) (by simp [Q.distinct]) (by simp)
  have he : reduced f M = (∑ z, Q.v z * star (Q.v z)) •
      vecMulVec (fun p => Q.W p.1 p.2) (star (fun p => Q.W p.1 p.2)) := by
    rw [reduced_eq f M N rfl]
    apply scalar_outer
    intro x y z
    let a := (M.split N rfl).symm ((x,y),z)
    obtain ⟨h,hz⟩ := M.read_split N rfl (x,y) z
    change (a i,a j) = (x,y) at h
    obtain ⟨hx,hy⟩ := Prod.mk.inj h
    change N.read a = z at hz
    change f a = _
    rw [Q.value,hx,hy]
    exact congrArg (Q.W x y * ·) (congrArg Q.v hz)
  have h := L.marginal hf
  rw [he] at h
  have hg := OpenCone.smul h (∑ z, Q.v z * star (Q.v z))⁻¹
  have hw (c : ℂ) (W : Op (D i × D j)) : ((P i).pair (P j)).encode (c • W) =
      c • ((P i).pair (P j)).encode W := rfl
  rw [hw,inv_smul_smul₀ Q.mass] at hg
  exact hg

end Change

end Holant.Pauli

