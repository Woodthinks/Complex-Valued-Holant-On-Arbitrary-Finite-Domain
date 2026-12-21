import Framework.RectangularPorts

/-! Swapping the vertex and edge sums on a directed network works for any finite type at each end. The two lists need not have equal lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace Holant.Framework.Rectangular
open Matrix Bond

variable {D L I V E : Type} {r : I → ℕ} (G : Wiring r V E Empty) {B : Bool → Type}
variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable [Fintype D] [DecidableEq D] [Fintype L]
variable [∀ b, Fintype (B b)] [∀ b, DecidableEq (B b)] {F : Alphabet D}
variable (H : (v : V) → Diagram F (Box G B v))

def flatten (U : Ops B D L) := U false*(U true)ᵀ

def factor (U : Ops B D L) (z : E × Sigma B → D) (w : E → L) (p : E × Bool) :=
  U p.2 (fun b => z (p.1,⟨p.2,b⟩)) (w p.1)

omit [Fintype L] in
theorem summand (U : Ops B D L) (w : E → L) :
    (Incidence.indexed G).term (contract G H U) w Empty.elim=
      ∑ z, (openEnds G H).eval z * ∏ p : E × Bool, factor U z w p := by
  symm
  unfold Wiring.term contract
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv (split G)
  intro z
  rw [expanded,← (ports G).prod_comp (factor U z w),Fintype.prod_sigma,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  apply congrArg ((H v).eval (split G z v) * ·)
  refine Finset.prod_congr rfl fun j _ => ?_
  unfold factor
  rw [← endpoint G w v j]
  rfl

abbrev Mat (B : Bool → Type) (D : Type) := Matrix (B false → D) (B true → D) ℂ

def entry (M : Mat B D) (z : Sigma B → D) :=
  M (fun b => z ⟨false,b⟩) (fun b => z ⟨true,b⟩)

theorem evaluation (U : Ops B D L) :
    (Incidence.indexed G).eval (contract G H U) Empty.elim=
      ∑ z, (openEnds G H).eval z *
        ∏ e : E, entry (flatten U) (fun y => z (e,y)) := by
  unfold Wiring.eval
  simp_rw [summand]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [entry,flatten,Matrix.mul_apply,Fintype.prod_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Fintype.prod_prod_type]
  apply congrArg ((openEnds G H).eval z * ·)
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.prod_bool,mul_comm];rfl

end Holant.Framework.Rectangular
