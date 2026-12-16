import Holant.Channel
import Holant.WordMatrix

/-!
# Infinitesimal operations through simultaneous substitutions

At each degree n, a direction is tested by the sum of its n single
insertions. Membership in the span of n-fold copies is an exact algebraic
test. It gives a Lie algebra by matrix multiplication, with no differentiability
or connectedness hypothesis on the set of returns.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Mixing

open Matrix Interpolation
open scoped Kronecker MatrixOrder ComplexOrder

variable {X Y Z W K : Type}

def mixed {n : ℕ} (M : Fin n → Op X) : Op (Fin n → X) :=
  Matrix.of fun x y => ∏ i, M i (x i) (y i)

def copies (S : Set (Op X)) (n : ℕ) := Submodule.span ℂ (tensor n '' S)

theorem copy_mem {S : Set (Op X)} {A : Op X} (h : A ∈ S) (n : ℕ) :
    tensor n A ∈ copies S n := Submodule.subset_span ⟨A,h,rfl⟩

theorem copies_mul [Fintype X] {S : Set (Op X)} (h : ∀ A ∈ S, ∀ B ∈ S, A * B ∈ S)
    {n : ℕ} {M N : Op (Fin n → X)} (hm : M ∈ copies S n) (hn : N ∈ copies S n) :
    M * N ∈ copies S n := by
  induction hm using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨A,ha,rfl⟩ := hx
    induction hn using Submodule.span_induction with
    | mem _ hy =>
      obtain ⟨B,hb,rfl⟩ := hy
      rw [← tensor_mul]
      exact copy_mem (h A ha B hb) n
    | zero => rw [Matrix.mul_zero]; exact (copies S n).zero_mem
    | add _ _ _ _ hx hy => rw [Matrix.mul_add]; exact (copies S n).add_mem hx hy
    | smul c _ _ hx => rw [Matrix.mul_smul]; exact (copies S n).smul_mem c hx
  | zero => rw [Matrix.zero_mul]; exact (copies S n).zero_mem
  | add _ _ _ _ hx hy => rw [Matrix.add_mul]; exact (copies S n).add_mem hx hy
  | smul c _ _ hx => rw [Matrix.smul_mul]; exact (copies S n).smul_mem c hx

theorem mixed_mul [Fintype X] {n : ℕ} (M N : Fin n → Op X) :
    mixed M * mixed N = mixed (fun i => M i * N i) := by
  ext i j
  simp only [mixed,Matrix.mul_apply,Matrix.of_apply,Fintype.prod_sum,Finset.prod_mul_distrib]

theorem mixed_star {n : ℕ} (M : Fin n → Op X) : (mixed M)ᴴ = mixed (fun i => (M i)ᴴ) := by
  ext i j
  simp [mixed,star_prod]

theorem copies_star {S : Set (Op X)} (h : ∀ A ∈ S, Aᴴ ∈ S)
    {n : ℕ} {M : Op (Fin n → X)} (hm : M ∈ copies S n) : Mᴴ ∈ copies S n := by
  induction hm using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨A,ha,rfl⟩ := hx
    change (mixed fun _ : Fin n => A)ᴴ ∈ copies S n
    rw [mixed_star]
    exact copy_mem (h _ ha) n
  | zero => rw [Matrix.conjTranspose_zero]; exact (copies S n).zero_mem
  | add _ _ _ _ hx hy => rw [Matrix.conjTranspose_add]; exact (copies S n).add_mem hx hy
  | smul c _ _ hx => rw [Matrix.conjTranspose_smul]; exact (copies S n).smul_mem _ hx

theorem copy_iff {S : Set (Op X)} {A : Op X} (n : ℕ) :
    tensor n A ∈ copies S n ↔ power n (tab A) ∈ layer (tab '' S) n := by
  constructor
  · intro hm
    have lift {M : Op (Fin n → X)} (h : M ∈ copies S n) :
        (fun i : Fin n → X × X => M (fun j => (i j).1) (fun j => (i j).2)) ∈
          layer (tab '' S) n := by
      induction h using Submodule.span_induction with
      | mem _ hx =>
        obtain ⟨B,hb,rfl⟩ := hx
        exact Submodule.subset_span ⟨tab B,⟨B,hb,rfl⟩,rfl⟩
      | zero => exact (layer _ _).zero_mem
      | add _ _ _ _ hx hy => exact (layer _ _).add_mem hx hy
      | smul c _ _ hx => exact (layer _ _).smul_mem c hx
    exact lift hm
  · intro hm
    have lift {f : (Fin n → X × X) → ℂ} (h : f ∈ layer (tab '' S) n) :
        (Matrix.of fun i j : Fin n → X => f (fun k => (i k,j k))) ∈ copies S n := by
      induction h using Submodule.span_induction with
      | mem _ hx =>
        obtain ⟨_,⟨B,hb,rfl⟩,rfl⟩ := hx
        exact copy_mem hb n
      | zero => exact (copies S n).zero_mem
      | add _ _ _ _ hx hy => exact (copies S n).add_mem hx hy
      | smul c _ _ hx => exact (copies S n).smul_mem c hx
    exact lift hm

theorem cone_iff_copies [Fintype X] {S : Set (Op X)} {A : Op X} :
    tab A ∈ cone (tab '' S) ↔ ∀ n, tensor n A ∈ copies S n := by
  simp only [copy_iff,cone_iff]

variable [DecidableEq X]

def slot {n : ℕ} (i : Fin n) (A : Op X) : Op (Fin n → X) :=
  mixed (fun j => if j = i then A else 1)

theorem slot_apply {n : ℕ} (i : Fin n) (A : Op X) (x y : Fin n → X) :
    slot i A x y = A (x i) (y i) *
      ∏ j ∈ Finset.univ.erase i, (1 : Op X) (x j) (y j) := by
  rw [slot,mixed,Matrix.of_apply,← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [↓reduceIte]
  refine congrArg (_ * ·) (Finset.prod_congr rfl fun j hj => ?_)
  simp only [(Finset.mem_erase.mp hj).1,↓reduceIte]

def insertion (n : ℕ) : Op X →ₗ[ℂ] Op (Fin n → X) where
  toFun A := ∑ i : Fin n, slot i A
  map_add' A B := by
    ext x y
    simp only [Matrix.sum_apply,slot_apply,Matrix.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' c A := by
    ext x y
    simp only [Matrix.sum_apply,slot_apply,Matrix.smul_apply,smul_eq_mul,RingHom.id_apply,
      Finset.mul_sum,mul_assoc]

theorem insertion_def (n : ℕ) (A : Op X) : insertion n A = ∑ i : Fin n, slot i A := rfl

def tangent (S : Set (Op X)) : Submodule ℂ (Op X) where
  carrier := {A | ∀ n, insertion n A ∈ copies S n}
  zero_mem' n := by rw [map_zero]; exact (copies S n).zero_mem
  add_mem' {A B} ha hb n := by rw [map_add]; exact (copies S n).add_mem (ha n) (hb n)
  smul_mem' c A ha n := by rw [map_smul]; exact (copies S n).smul_mem c (ha n)

variable {S : Set (Op X)} {A B : Op X}

theorem tangent_iff : A ∈ tangent S ↔ ∀ n, insertion n A ∈ copies S n := Iff.rfl

theorem tangent_star (h : ∀ M ∈ S, Mᴴ ∈ S) (ha : A ∈ tangent S) : Aᴴ ∈ tangent S := by
  intro n
  have he (i : Fin n) : slot i Aᴴ = (slot i A)ᴴ := by
    rw [slot,slot,mixed_star]
    simp [apply_ite Matrix.conjTranspose]
  rw [insertion_def]
  simp only [he,← Matrix.conjTranspose_sum]
  exact copies_star h (ha n)

variable [Fintype X]

theorem slot_mul {n : ℕ} (i : Fin n) (A B : Op X) : slot i A * slot i B = slot i (A * B) := by
  rw [slot,slot,mixed_mul,slot]
  apply congrArg mixed
  funext j
  split <;> simp

theorem slot_comm {n : ℕ} {i j : Fin n} (h : i ≠ j) (A B : Op X) :
    slot i A * slot j B = slot j B * slot i A := by
  rw [slot,slot,mixed_mul,mixed_mul]
  apply congrArg mixed
  funext k
  by_cases hk : k = i
  · simp [hk,h]
  · simp [hk]

theorem insertion_bracket (n : ℕ) (A B : Op X) :
    insertion n (A * B - B * A) =
      insertion n A * insertion n B - insertion n B * insertion n A := by
  simp only [map_sub,insertion_def,Matrix.sum_mul,Matrix.mul_sum]
  rw [Finset.sum_comm (f := fun i j => slot j A * slot i B),← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [slot_mul,slot_mul]
  · intro j _ hji
    rw [slot_comm (Ne.symm hji),sub_self]

theorem tangent_bracket (h : ∀ M ∈ S, ∀ N ∈ S, M * N ∈ S)
    (ha : A ∈ tangent S) (hb : B ∈ tangent S) : A * B - B * A ∈ tangent S := by
  intro n
  rw [insertion_bracket]
  exact (copies S n).sub_mem (copies_mul h (ha n) (hb n)) (copies_mul h (hb n) (ha n))

end Holant.Channel.Mixing