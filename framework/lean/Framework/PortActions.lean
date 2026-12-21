import Framework.ChainSlides

/-! Linear operators acting on one slot form a right action. Distinct slots commute. Equality of the tensors is equivalent to equality on all one-slot columns. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace Holant.Framework.Sliding
open Matrix Structure PortSpan Incidence
variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}
variable (f : Tensor D n)

def act (i : Fin n) (A : Matrix D D ℂ) := localize f (atSite i A)

theorem evaluate (i : Fin n) (A : Matrix D D ℂ) (x : Fin n → D) :
    act f i A x=(Aᵀ *ᵥ slice f i x) (x i) := by
  simpa only [act,transpose_transpose] using one_site f i Aᵀ x

theorem column_test (i : Fin n) (A B : Matrix D D ℂ) :
    act f i A=act f i B ↔ ∀ x, Aᵀ *ᵥ slice f i x=Bᵀ *ᵥ slice f i x := by
  constructor
  · intro h x
    funext d
    have u := congrFun h (Function.update x i d)
    have e : slice f i (Function.update x i d)=slice f i x := by funext j; simp [slice]
    rw [evaluate,evaluate,e,Function.update_self] at u
    exact u
  intro h
  funext x
  rw [evaluate,evaluate,h x]

theorem identity (i : Fin n) : act f i 1=f := by
  funext x
  rw [evaluate,transpose_one,one_mulVec,update_column]

theorem linear (i : Fin n) (A B : Matrix D D ℂ) :
    act f i (A+B)=act f i A+act f i B := by
  funext x
  rw [Pi.add_apply,evaluate,evaluate,evaluate,transpose_add,add_mulVec,Pi.add_apply]

theorem scale (i : Fin n) (a : ℂ) (A : Matrix D D ℂ) :
    act f i (a • A)=a • act f i A := by
  funext x
  rw [Pi.smul_apply,evaluate,evaluate,transpose_smul,smul_mulVec,Pi.smul_apply]

theorem sequential (i : Fin n) (A B : Matrix D D ℂ) :
    act (act f i A) i B=act f i (A*B) := by
  unfold act
  rw [composite]
  congr 1
  funext j
  by_cases e : j=i
  · subst j;simp [atSite]
  simp [atSite,e]

theorem parallel (i j : Fin n) (d : i≠j) (A B : Matrix D D ℂ) :
    act (act f i A) j B=act (act f j B) i A := by
  unfold act
  rw [composite,composite]
  congr 1
  funext k
  by_cases p : k=i
  · subst k;simp [atSite,d]
  simp [atSite,p]

end Holant.Framework.Sliding
