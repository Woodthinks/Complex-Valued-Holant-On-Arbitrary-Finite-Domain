import Framework.IndexedModels

/-! The observable quotient on a boundary is the column space of the connection matrix. The proof identifies its kernel with the radical against the entire diagram span. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Observed.Model
open Spaces

variable {k : ℕ} {r : Fin k → ℕ} {D A : Type}
variable [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A] (M : Model r D)

abbrev Q (M : Model r D) (A : Type) [Fintype A] [DecidableEq A] :=
  Space (A := A) M.labels

def state (G : Pattern r A) : M.Q A := view M.labels ⟨_,M.read_mem G⟩

def column (G : Pattern r A) (H : Pattern r A) := test (M.read G) (M.read H)

def connection (A : Type) [Fintype A] [DecidableEq A] :=
  Submodule.span ℂ (Set.range (M.column (A := A)))

def inspect (A : Type) [Fintype A] [DecidableEq A] :
    on M.labels A →ₗ[ℂ] (Pattern r A → ℂ) where
  toFun x G := test x.val (M.read G)
  map_add' _ _ := by ext; simp [test,add_mul,Finset.sum_add_distrib]
  map_smul' _ _ := by ext; simp [test,Finset.mul_sum,mul_assoc]

theorem radical :
    LinearMap.ker (Letters.probe M.labels A)=LinearMap.ker (M.inspect A) := by
  ext x
  rw [show x=x-0 from (sub_zero x).symm,← kernel,tests,sub_zero,LinearMap.mem_ker]
  constructor
  · intro h
    exact funext fun G => (h (M.mark G)).trans (by simp [test])
  intro h G
  obtain ⟨H,rfl⟩ := M.mark.surjective G
  exact (congrFun h H).trans (by simp [test])

theorem columns : LinearMap.range (M.inspect A)=M.connection A := by
  apply le_antisymm
  · rintro z ⟨⟨x,k⟩,rfl⟩
    change (fun G => test x (M.read G)) ∈ M.connection A
    induction k using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨G,rfl⟩ := h
      obtain ⟨H,rfl⟩ := M.mark.surjective G
      exact Submodule.subset_span ⟨H,rfl⟩
    | zero => simp [test];exact (M.connection A).zero_mem
    | add a b _ _ s t =>
      convert (M.connection A).add_mem s t using 1
      ext; simp [test,add_mul,Finset.sum_add_distrib]
    | smul c a _ h =>
      convert (M.connection A).smul_mem c h using 1
      ext; simp [test,Finset.mul_sum,mul_assoc]
  apply Submodule.span_le.mpr
  rintro _ ⟨G,rfl⟩
  exact ⟨⟨_,M.read_mem G⟩,rfl⟩

def identify (A : Type) [Fintype A] [DecidableEq A] : M.Q A ≃ₗ[ℂ] M.connection A :=
  (Submodule.quotEquivOfEq _ _ M.radical).trans
    ((M.inspect A).quotKerEquivRange.trans (LinearEquiv.ofEq _ _ M.columns))

theorem coordinate (x : on M.labels A) :
    (M.identify A (view M.labels x)).val=M.inspect A x := rfl

theorem generator (G : Pattern r A) : (M.identify A (M.state G)).val=M.column G := rfl

end Holant.Framework.Observed.Model
