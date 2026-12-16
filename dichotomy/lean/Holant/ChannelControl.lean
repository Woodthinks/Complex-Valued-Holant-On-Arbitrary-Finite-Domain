import Holant.ChannelAccess
import Holant.ChannelPlacement
import Holant.ChannelGraph

/-!
# Conditional operators on physical wires

Control sectors are ordinary orthogonal projections, of arbitrary positive
rank. The workspace conditional is a matrix-valued function of the sector.
No eigenvector selecting a single copy of a repeated sector is used.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Register

open Matrix Interpolation
open scoped Kronecker MatrixOrder ComplexOrder

variable {X Y Z W K : Type}

variable {I : Type} [Fintype I] [DecidableEq I]

variable {ι : Type} {β : ι → Type}
variable {a : Mixing.Tag β X} {b : Mixing.Tag β Y}
variable {Γ : Mixing.TypedReturns β}


variable {F : I → Op X}

def control (F : I → Op X) (V : I → Op Y) := ∑ i, F i ⊗ₖ V i

def table (F : I → Op X) (A : Op I) := control F fun i => controlled F (A i)

def pairLabels (F : I → Op X) (p : I × I) := F p.1 ⊗ₖ F p.2

omit [DecidableEq I] in
theorem table_eq (F : I → Op X) (A : Op I) :
    table F A = controlled (pairLabels F) (tab A) := by
  rw [table,control,controlled,Fintype.sum_prod_type]
  ext ⟨x,y⟩ ⟨u,v⟩
  simp only [controlled,pairLabels,tab,Matrix.sum_apply,Matrix.kronecker_apply,
    Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_left_comm]

omit [DecidableEq I] in
theorem table_graph (F : I → Op X) (W : Matrix I I ℝ) :
    table F (W.map Complex.ofReal) = Mixing.graphArray F W := by
  rw [table_eq,controlled,Fintype.sum_prod_type]
  rfl

omit [DecidableEq I] in
theorem control_adj (F : I → Op X) (V : I → Op Y) (h : ∀ i, (F i)ᴴ = F i) :
    (control F V)ᴴ = control F fun i => (V i)ᴴ := by
  simp only [control,Matrix.conjTranspose_sum,Matrix.conjTranspose_kronecker,h]

omit [DecidableEq I] in
theorem control_trace [Fintype Y] (F : I → Op X) (V : I → Op Y) :
    left (control F V) = controlled F (fun i => trace (V i)) := by
  ext i j
  simp only [left,of_apply,control,controlled,Matrix.sum_apply,Matrix.kronecker_apply,Matrix.smul_apply,
    trace,diag_apply,smul_eq_mul]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum,mul_comm]

theorem table_one (F : I → Op X) : table F 1 = control F F := by
  unfold table
  congr 1
  funext i
  simp [controlled,one_apply,ite_smul]

omit [Fintype I] [DecidableEq I] in
theorem kronecker_ne {A : Op X} {B : Op Y} (ha : A ≠ 0) (hb : B ≠ 0) : A ⊗ₖ B ≠ 0 := by
  obtain ⟨i,j,hij⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra! h
    exact ha (by ext i j; exact h i j)
  obtain ⟨k,l,hkl⟩ : ∃ k l, B k l ≠ 0 := by
    by_contra! h
    exact hb (by ext k l; exact h k l)
  intro he
  exact mul_ne_zero hij hkl (congrFun (congrFun he (i,k)) (j,l))

variable [Fintype X] [DecidableEq X]

def fstSlot (F : I → Op X) (i : I) := F i ⊗ₖ (1 : Op X)
def sndSlot (F : I → Op X) (i : I) := (1 : Op X) ⊗ₖ F i

omit [DecidableEq I] [Fintype X] in
theorem fst_total (F : I → Op X) (h : ∑ i, F i = 1) : ∑ i, fstSlot F i = 1 := by
  have he : ∑ i, fstSlot F i = (∑ i, F i) ⊗ₖ (1 : Op X) := by
    ext ⟨x,y⟩ ⟨u,v⟩
    simp only [fstSlot,Matrix.sum_apply,Matrix.kronecker_apply,Finset.sum_mul]
  rw [he,h,Matrix.one_kronecker_one]

omit [DecidableEq I] [Fintype X] in
theorem snd_total (F : I → Op X) (h : ∑ i, F i = 1) : ∑ i, sndSlot F i = 1 := by
  have he : ∑ i, sndSlot F i = (1 : Op X) ⊗ₖ (∑ i, F i) := by
    ext ⟨x,y⟩ ⟨u,v⟩
    simp only [sndSlot,Matrix.sum_apply,Matrix.kronecker_apply,Finset.mul_sum]
  rw [he,h,Matrix.one_kronecker_one]

omit [Fintype I] [DecidableEq I] in
theorem sector_eq (F : I → Op X) :
    sector (fstSlot F) (sndSlot F) = pairLabels F := by
  funext p
  rw [sector,fstSlot,sndSlot,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,pairLabels]

omit [DecidableEq I] in
theorem Resolution.joint (h : Resolution F) : Joint (fstSlot F) (sndSlot F) := by
  have h1 (i : I) : (1 : Op X) ≠ 0 := by
    intro he
    exact h.nz i (by rw [← Matrix.mul_one (F i),he,Matrix.mul_zero])
  refine ⟨⟨?_,?_,?_,fun i => kronecker_ne (h.nz i) (h1 i),fst_total _ h.total⟩,
    ⟨?_,?_,?_,fun i => kronecker_ne (h1 i) (h.nz i),snd_total _ h.total⟩,?_,?_⟩
  · intro i; simp only [fstSlot,conjTranspose_kronecker,h.adj,conjTranspose_one]
  · intro i; simp only [fstSlot,← Matrix.mul_kronecker_mul,h.idem,Matrix.one_mul]
  · intro i j hij
    rw [fstSlot,fstSlot,← Matrix.mul_kronecker_mul,h.orth i j hij,Matrix.zero_kronecker]
  · intro i; simp only [sndSlot,conjTranspose_kronecker,h.adj,conjTranspose_one]
  · intro i; simp only [sndSlot,← Matrix.mul_kronecker_mul,h.idem,Matrix.one_mul]
  · intro i j hij
    rw [sndSlot,sndSlot,← Matrix.mul_kronecker_mul,h.orth i j hij,Matrix.kronecker_zero]
  · intro i j
    simp only [fstSlot,sndSlot,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  · intro i j
    change sector (fstSlot F) (sndSlot F) (i,j) ≠ 0
    rw [sector_eq]
    exact kronecker_ne (h.nz i) (h.nz j)

omit [DecidableEq I] in
theorem Resolution.pairs (h : Resolution F) : Resolution (pairLabels F) :=
  sector_eq F ▸ h.joint.resolution

omit [DecidableEq I] in
theorem Resolution.control_mul [Fintype Y] (h : Resolution F) (V W : I → Op Y) :
    control F V * control F W = control F (fun i => V i * W i) := by
  rw [control,control,control,Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [← Matrix.mul_kronecker_mul,h.idem]
  · intro j _ hji
    rw [← Matrix.mul_kronecker_mul,h.orth _ _ hji.symm,Matrix.zero_kronecker]

omit [DecidableEq I] in
theorem Resolution.control_const (h : Resolution F) (B : Op Y) :
    control F (fun _ => B) = (1 : Op X) ⊗ₖ B := by
  ext ⟨x,y⟩ ⟨u,v⟩
  simp only [control,Matrix.sum_apply,Matrix.kronecker_apply,← Finset.sum_mul]
  rw [← Matrix.sum_apply,h.total]

omit [DecidableEq I] in
theorem Resolution.table_hadamard (h : Resolution F) (A B : Op I) :
    table F (A ⊙ B) = table F A * table F B := by
  rw [table_eq,table_eq,table_eq,h.pairs.prod]
  rfl

omit [DecidableEq I] [Fintype X] [DecidableEq X] in
theorem table_transpose (F : I → Op X) (A : Op I) :
    table F Aᵀ = (table F A).submatrix (Equiv.prodComm X X) (Equiv.prodComm X X) := by
  rw [table_eq,table_eq,controlled,controlled,Fintype.sum_prod_type,Fintype.sum_prod_type]
  ext ⟨x,y⟩ ⟨u,v⟩
  simp only [tab,transpose_apply,pairLabels,submatrix_apply,Equiv.prodComm_apply,Prod.swap_prod_mk,Matrix.sum_apply,
    Matrix.smul_apply,Matrix.kronecker_apply,smul_eq_mul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

omit [DecidableEq I] in
theorem Resolution.table_adjoint (h : Resolution F) (A : Op I) :
    table F Aᴴ = (table F Aᵀ)ᴴ := by
  rw [table_eq,table_eq]
  simp only [controlled,conjTranspose_sum,conjTranspose_smul,h.pairs.adj,tab,conjTranspose_apply,
    transpose_apply]

end Holant.Channel.Register