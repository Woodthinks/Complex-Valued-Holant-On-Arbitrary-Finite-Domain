import Framework.ChargeRank

/-! Two tensors on a fixed ordered boundary are observationally equal when every possible opposite diagram gives the same closed scalar. The same test works on the entire opposite span. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Observed
open Spaces

variable {D A : Type} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]

def test (x y : Table D A) := ∑ i, x i * y i

omit [DecidableEq D] in
theorem swap (x y : Table D A) : test x y=test y x :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

variable (F : Alphabet D)

def Seen (x y : Table D A) := ∀ z ∈ on F A, test x z=test y z

theorem tests (x y : Table D A) :
    Seen F x y ↔ ∀ G : Diagram F A, test x G.eval=test y G.eval := by
  refine ⟨fun h G => h _ (diagram G),?_⟩
  intro t z h
  induction h using Submodule.span_induction with
  | mem _ k => obtain ⟨G,rfl⟩ := k; exact t G
  | zero => simp [test]
  | add s r _ _ k m =>
    simp only [test,Pi.add_apply,mul_add,Finset.sum_add_distrib] at k m ⊢
    rw [k,m]
  | smul c s _ k =>
    simp only [test,Pi.smul_apply,smul_eq_mul,mul_left_comm (x _),mul_left_comm (y _),
      ← Finset.mul_sum] at k ⊢
    rw [k]

theorem kernel (x y : on F A) :
    Seen F x.val y.val ↔ x-y ∈ LinearMap.ker (Letters.probe F A) := by
  rw [LinearMap.mem_ker,map_sub,sub_eq_zero]
  exact ⟨fun h => funext fun z => h _ z.property,fun h z k => congrFun h ⟨z,k⟩⟩

abbrev Space := on F A ⧸ LinearMap.ker (Letters.probe F A)

def view (x : on F A) : Space (A := A) F :=
  (LinearMap.ker (Letters.probe F A)).mkQ x

theorem eq_iff (x y : on F A) : view F x=view F y ↔ Seen F x.val y.val := by
  rw [kernel,view,view,← sub_eq_zero,← map_sub,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]

theorem separates (x : on F A) :
    view F x=0 ↔ ∀ G : Diagram F A, test x.val G.eval=0 := by
  have z : view F (0 : on F A)=0 := map_zero _
  rw [← z,eq_iff,tests]
  simp [test]

end Holant.Framework.Observed
