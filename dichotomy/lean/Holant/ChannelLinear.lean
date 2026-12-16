import Holant.ChannelVariation

/-!
# Linear substitution and contraction of infinitesimal tensors

A linear wiring acts independently on synchronized positions. In a
bilinear wiring with vanishing one-sided values, the cross terms with
insertions in different positions vanish. The surviving diagonal terms
give the sum of single insertions of the contracted tensor.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Mixing

open Matrix Interpolation
open scoped Kronecker MatrixOrder ComplexOrder

variable {X Y Z W K : Type}

variable [Fintype X] [DecidableEq X] {n : ℕ}

def basisCell (p : X × X) : Op X := Matrix.single p.1 p.2 1

theorem cellExpansion (A : Op X) : ∑ p : X × X, A p.1 p.2 • basisCell p = A := by
  rw [Fintype.sum_prod_type]
  simp only [basisCell,Matrix.smul_single,smul_eq_mul,mul_one]
  exact (Matrix.matrix_eq_sum_single A).symm

theorem imageExpansion (f : Op X →ₗ[ℂ] Op Y) (A : Op X) (i j : Y) :
    f A i j = ∑ p : X × X, A p.1 p.2 * f (basisCell p) i j := by
  have h := congrArg (fun M : Op X => f M i j) (cellExpansion A).symm
  simpa only [map_sum,map_smul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] using h

def linearCopies (n : ℕ) (f : Op X →ₗ[ℂ] Op Y) :
    Op (Fin n → X) →ₗ[ℂ] Op (Fin n → Y) where
  toFun M := ∑ p : Fin n → X × X, M (fun k => (p k).1) (fun k => (p k).2) •
    mixed (fun i => f (basisCell (p i)))
  map_add' M N := by simp only [Matrix.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c M := by
    simp only [Matrix.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.smul_sum,mul_smul]

theorem linearCopies_mixed (f : Op X →ₗ[ℂ] Op Y) (A : Fin n → Op X) :
    linearCopies n f (mixed A) = mixed (fun i => f (A i)) := by
  ext x y
  conv =>
    rhs
    rw [mixed,Matrix.of_apply,Finset.prod_congr rfl (fun i _ => imageExpansion f (A i) (x i) (y i)),
      Fintype.prod_sum]
  simp only [linearCopies,LinearMap.coe_mk,AddHom.coe_mk,mixed,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul, Matrix.of_apply,
    Finset.prod_mul_distrib]

theorem linearCopies_tensor (f : Op X →ₗ[ℂ] Op Y) (A : Op X) :
    linearCopies n f (tensor n A) = tensor n (f A) :=
  linearCopies_mixed f (fun _ => A)

def synchronized (M : Op (Fin n → X)) (N : Op (Fin n → Y)) : Op (Fin n → X × Y) :=
  Matrix.of fun i j => M (fun k => (i k).1) (fun k => (j k).1) *
    N (fun k => (i k).2) (fun k => (j k).2)

omit [Fintype X] [DecidableEq X] in
theorem synchronized_mixed (A : Fin n → Op X) (B : Fin n → Op Y) :
    synchronized (mixed A) (mixed B) = mixed (fun i => A i ⊗ₖ B i) := by
  ext i j
  exact (Finset.prod_mul_distrib (s := Finset.univ) (f := fun k => A k (i k).1 (j k).1)
    (g := fun k => B k (i k).2 (j k).2)).symm

def syncLeft (M : Op (Fin n → X)) : Op (Fin n → Y) →ₗ[ℂ] Op (Fin n → X × Y) where
  toFun N := synchronized M N
  map_add' N P := by ext; simp [synchronized,mul_add]
  map_smul' c N := by ext; simp [synchronized,mul_left_comm]

def syncRight (N : Op (Fin n → Y)) : Op (Fin n → X) →ₗ[ℂ] Op (Fin n → X × Y) where
  toFun M := synchronized M N
  map_add' M P := by ext; simp [synchronized,add_mul]
  map_smul' c M := by ext; simp [synchronized,mul_assoc]

variable [DecidableEq Y] [Fintype Y] [DecidableEq Z] [Fintype Z]

omit [DecidableEq Y] in
theorem linear_transfer {S : Set (Op X)} {T : Set (Op Y)} (f : Op X →ₗ[ℂ] Op Y)
    (hf : ∀ A ∈ S, tab (f A) ∈ cone (tab '' T))
    {M : Op (Fin n → X)} (hm : M ∈ copies S n) : linearCopies n f M ∈ copies T n := by
  have he : copies S n ≤ (copies T n).comap (linearCopies n f) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨A,ha,rfl⟩
    rw [SetLike.mem_coe,Submodule.mem_comap,linearCopies_tensor]
    exact cone_iff_copies.mp (hf A ha) n
  exact he hm

theorem tangent_linear {S : Set (Op X)} {T : Set (Op Y)} (f : Op X →ₗ[ℂ] Op Y)
    (hf : ∀ A ∈ S, tab (f A) ∈ cone (tab '' T)) (hu : f 1 = 1)
    {A : Op X} (ha : A ∈ tangent S) : f A ∈ tangent T := by
  intro n
  have he := linear_transfer f hf (ha n)
  rw [insertion_def,map_sum] at he
  simp only [slot,linearCopies_mixed,apply_ite f,hu] at he
  exact he

omit [DecidableEq Z] in
theorem pair_transfer {S : Set (Op X)} {T : Set (Op Y)} {R : Set (Op Z)}
    (f : Op (X × Y) →ₗ[ℂ] Op Z)
    (hf : ∀ A ∈ S, ∀ B ∈ T, tab (f (A ⊗ₖ B)) ∈ cone (tab '' R))
    {M : Op (Fin n → X)} {N : Op (Fin n → Y)} (hm : M ∈ copies S n) (hn : N ∈ copies T n) :
    linearCopies n f (synchronized M N) ∈ copies R n := by
  have he : copies S n ≤
      (copies R n).comap ((linearCopies n f).comp (syncRight N)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨A,ha,rfl⟩
    have he' : copies T n ≤
        (copies R n).comap ((linearCopies n f).comp (syncLeft (tensor n A))) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨B,hb,rfl⟩
      change linearCopies n f
        (synchronized (mixed fun _ => A) (mixed fun _ => B)) ∈ copies R n
      rw [synchronized_mixed,linearCopies_mixed]
      exact cone_iff_copies.mp (hf A ha B hb) n
    exact he' hn
  exact he hm

omit [Fintype X] [DecidableEq X] in
theorem mixed_zero (M : Fin n → Op X) (i : Fin n) (hi : M i = 0) : mixed M = 0 := by
  ext x y
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi,Matrix.zero_apply])

theorem pair_contraction {S : Set (Op X)} {T : Set (Op Y)} {R : Set (Op Z)}
    (f : Op (X × Y) →ₗ[ℂ] Op Z)
    (hf : ∀ A ∈ S, ∀ B ∈ T, tab (f (A ⊗ₖ B)) ∈ cone (tab '' R))
    (hu : f 1 = 1) {A : Op X} {B : Op Y} (ha : A ∈ tangent S) (hb : B ∈ tangent T)
    (hz : f (A ⊗ₖ (1 : Op Y)) = 0) : f (A ⊗ₖ B) ∈ tangent R := by
  intro n
  have he := pair_transfer f hf (ha n) (hb n)
  have hs : synchronized (insertion n A) (insertion n B) =
      ∑ i : Fin n, ∑ j : Fin n, synchronized (slot i A) (slot j B) := by
    rw [insertion_def,insertion_def]
    change syncRight (∑ j : Fin n, slot j B) (∑ i : Fin n, slot i A) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_sum (syncLeft (slot i A)) _ _)
  rw [hs,map_sum] at he
  have hmain (i : Fin n) : linearCopies n f (∑ j : Fin n, synchronized (slot i A) (slot j B)) =
      slot i (f (A ⊗ₖ B)) := by
    rw [map_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · rw [slot,slot,synchronized_mixed,linearCopies_mixed,slot]
      apply congrArg mixed
      funext j
      split
      · rfl
      · rw [Matrix.one_kronecker_one,hu]
    · intro j _ hji
      rw [slot,slot,synchronized_mixed,linearCopies_mixed]
      apply mixed_zero _ i
      simp only [↓reduceIte,Ne.symm hji,hz]
  simp only [hmain] at he
  exact he

end Holant.Channel.Mixing