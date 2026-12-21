import Framework.BranchCharge
import Framework.TaggedNetwork

/-! The incidence bijection counts every radical token once with each sign. Nonnegative vertex charges must consequently vanish at every vertex. -/
set_option autoImplicit false
set_option maxHeartbeats 1170000
noncomputable section
namespace Holant.Framework.Reached
open Bond Realification
variable {I V E : Type} {r : I → ℕ} (G : Wiring r V E Empty) (c : E → Choice)
variable [Fintype V] [Fintype E]

def palette (v : V) (i : Fin (r (G.label v))) := tags c (ports G ⟨v,i⟩)

theorem local_cost (m : Choice) : charge (tag m true)+charge (tag m false)=0 := by
  rcases m with (b|b) <;> cases b <;> rfl

theorem total :
    ∑ v, ∑ j, charge (palette G c v j)=0 := by
  have z : (∑ p, charge (tags c p))=0 := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_eq_zero
    intro e _
    rw [Fintype.sum_bool]
    exact local_cost (c e)
  rw [← (ports G).sum_comp (fun p => charge (tags c p)),Fintype.sum_sigma] at z
  exact z

theorem uniform (h : ∀ v, Viable (palette G c v)) (v : V)
    (k : 3 ≤ r (G.label v) ∨ ∃ i, palette G c v i=.main) :
    ∀ i, palette G c v i=.main := by
  have z := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => (h j).1)).mp (total G c)
  exact (h v).2 (z v (Finset.mem_univ _)) k

omit [Fintype V] [Fintype E] in
theorem at_end (p : E × Bool) :
    palette G c (owner G p) ((ports G).symm p).2=tags c p := by
  exact congrArg (tags c) ((ports G).apply_symm_apply p)

theorem both (m : Choice) (b : Bool) : tag m b=.main ↔ m=.inl true := by
  rcases m with (u|u) <;> cases u <;> cases b <;> decide

end Holant.Framework.Reached
