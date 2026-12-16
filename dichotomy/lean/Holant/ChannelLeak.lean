import Holant.ChannelRegister
import Holant.WordMatrix

/-!
# Rigidity of supported lifts

Choose a subset of the actual representatives of least linear-span
dimension whose polynomial hull still contains P. Every principal open
restriction at P preserves this span. Keeping one lift fixed makes the
cross-Gram entries linear in a second lift. The bounded-power test on
cross-Gram matrices then excludes every forbidden block simultaneously,
without any density assumption in the analytic topology.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Register

open Matrix Interpolation
open scoped Kronecker MatrixOrder ComplexOrder

variable {X Y Z W K : Type}

variable {I : Type} [Fintype I] [DecidableEq I]


open Module

def Stable (V : Set (X → ℂ)) (p : X → ℂ) : Prop :=
  ∀ g : (X → ℂ) → ℂ, Regular g → g p ≠ 0 →
    Submodule.span ℂ {x | x ∈ V ∧ g x ≠ 0} = Submodule.span ℂ V

theorem sparse_hull [Fintype X] {V : Set (X → ℂ)} {p : X → ℂ} (h : p ∈ hull V) :
    ∃ T ⊆ V, p ∈ hull T ∧ Stable T p := by
  classical
  let C (n : ℕ) := ∃ T ⊆ V, p ∈ hull T ∧ finrank ℂ (Submodule.span ℂ T) = n
  have hc : ∃ n, C n := ⟨_,V,Set.Subset.rfl,h,rfl⟩
  obtain ⟨T,ht,hp,hd⟩ := Nat.find_spec hc
  refine ⟨T,ht,hp,fun g hg hgp => Submodule.eq_of_le_of_finrank_le
    (Submodule.span_mono (fun _ hx => hx.1)) ?_⟩
  rw [hd]
  exact Nat.find_min' hc ⟨_,fun _ hx => ht hx.1,hull_restrict hg hp hgp,rfl⟩

theorem Stable.eq_zero {V : Set (X → ℂ)} {p : X → ℂ} (h : Stable V p)
    {g : (X → ℂ) → ℂ} (hg : Regular g) (hp : g p ≠ 0)
    (l : (X → ℂ) →ₗ[ℂ] ℂ) (hz : ∀ x ∈ V, g x ≠ 0 → l x = 0)
    {x : X → ℂ} (hx : x ∈ Submodule.span ℂ V) : l x = 0 := by
  have hl : Submodule.span ℂ {x | x ∈ V ∧ g x ≠ 0} ≤ LinearMap.ker l :=
    Submodule.span_le.mpr fun y hy => hz y hy.1 hy.2
  rw [h g hg hp] at hl
  exact hl hx

/-- An orthogonal resolution of a physical bundle. -/
structure Resolution (F : I → Op X) [Fintype X] [DecidableEq X] : Prop where
  adj : ∀ i, (F i)ᴴ = F i
  idem : ∀ i, F i * F i = F i
  orth : ∀ i j, i ≠ j → F i * F j = 0
  nz : ∀ i, F i ≠ 0
  total : ∑ i, F i = 1

variable [Fintype X]

def part (F : I → Op X) (N : Op X) (i j : I) : Op X := F i * N * F j

def cross (F : I → Op X) (N M : Op X) : Op I :=
  Matrix.of fun i j => trace ((part F N i j)ᴴ * part F M i j)

def crossLinear (F : I → Op X) (N : Op X) (i j : I) : (X × X → ℂ) →ₗ[ℂ] ℂ where
  toFun m := cross F N (mat m) i j
  map_add' m n := by
    have he : mat (m+n) = mat m + mat n := rfl
    simp only [he,cross,part,of_apply,Matrix.mul_add,Matrix.add_mul,trace_add]
  map_smul' a m := by
    have he : mat (a • m) = a • mat m := rfl
    simp only [he,cross,part,of_apply,Matrix.mul_smul,Matrix.smul_mul,trace_smul]
    rfl

omit [Fintype I] [DecidableEq I] in
theorem regular_cross (F : I → Op X) (N : Op X) (i j : I) :
    Regular fun m : X × X → ℂ => cross F N (mat m) i j := by
  simp only [cross,part,trace,diag_apply,of_apply,Matrix.mul_apply,mat]
  exact Regular.sum fun _ => Regular.sum fun _ =>
    (Regular.const _).mul (Regular.sum fun _ =>
      (Regular.sum fun _ => (Regular.const _).mul (Regular.var _)).mul (Regular.const _))

/-- The labels of F appear on P and reduce P. -/
structure Active (F : I → Op X) (P : Op X) : Prop where
  herm : Pᴴ = P
  idem : P * P = P
  comm : ∀ i, F i * P = P * F i
  nz : ∀ i, F i * P ≠ 0

variable {F : I → Op X} {P N : Op X}

omit [Fintype I] [DecidableEq I] in
theorem Active.compress (a : Active F P) (h : P * N = P) (i j : I) :
    P * part F N i j = part F P i j := by
  unfold part
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← a.comm,Matrix.mul_assoc (F i) P N,h]

omit [Fintype I] [DecidableEq I] in
theorem Active.cross_self (a : Active F P) (h : P * N = P) (i j : I) :
    cross F N P i j = cross F P P i j := by
  have he := congrArg Matrix.conjTranspose (a.compress h i j)
  rw [conjTranspose_mul,a.herm] at he
  change trace ((part F N i j)ᴴ * part F P i j) = trace ((part F P i j)ᴴ * part F P i j)
  rw [← he,Matrix.mul_assoc,a.compress a.idem]

variable [DecidableEq X]

theorem Active.test_cross (a : Active F P) (hf : Resolution F) (h : P * N = P) :
    test (cross F N P) ≠ 0 := by
  apply test_diag
  · intro i j hij
    rw [a.cross_self h]
    have hz : part F P i j = 0 := by
      rw [part,a.comm,Matrix.mul_assoc,hf.orth i j hij,Matrix.mul_zero]
    simp [cross,hz]
  · intro i
    rw [a.cross_self h]
    change trace ((part F P i i)ᴴ * part F P i i) ≠ 0
    rw [Ne,trace_conjTranspose_mul_self_eq_zero_iff]
    rw [part,a.comm,Matrix.mul_assoc,hf.idem,← a.comm]
    exact a.nz _

variable {S : Supply I}

/-- On every minimal-span family, a lift preserves each classical class
whose label can be observed by taking cross-Gram matrices. -/
theorem Stable.no_leak {T : Set (X × X → ℂ)} (st : Stable T (tab P))
    (hf : Resolution F) (a : Active F P)
    (h : P * N = P) (hn : tab N ∈ Submodule.span ℂ T)
    (hs : ∀ m ∈ T, cross F N (mat m) ∈ S.gates)
    {i j : I} (hij : ¬ Rel S i j) : part F N i j = 0 := by
  let g := fun m : X × X → ℂ => test (cross F N (mat m))
  have hg : Regular g := regular_test (regular_cross F N)
  have hp : g (tab P) ≠ 0 := a.test_cross hf h
  have hz : crossLinear F N i j (tab N) = 0 := by
    apply st.eq_zero hg hp _ _ hn
    intro m hm hne
    by_contra h'
    exact hij (rel_of_test (hs m hm) hne h')
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hz

end Holant.Channel.Register