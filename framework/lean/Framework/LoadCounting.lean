import Framework.Connected

/-! Double counting on the incidence bijection. A local vertex bound and an edge bound force equality at every port when the minimum degree is two. -/
set_option autoImplicit false
set_option maxHeartbeats 1040000
noncomputable section
namespace Holant.Framework.Sliding
open Bond Realification
variable {I V E : Type} {r : I → ℕ} (G : Wiring r V E Empty) [Fintype V] [Fintype E]
variable (a : E × Bool → ℕ)

def load (v : V) := ∑ i, a (ports G ⟨v,i⟩)
def around (p : E × Bool) := load G a (owner G p)
def both (p : E × Bool) := a (p.1,false)+a (p.1,true)

theorem total : ∑ v, load G a v=∑ p, a p := by
  rw [← (ports G).sum_comp a,Fintype.sum_sigma]
  rfl

theorem degrees : ∑ v, r (G.label v) * load G a v=∑ p, around G a p := by
  rw [← (ports G).sum_comp (around G a),Fintype.sum_sigma]
  simp only [around,owner,Equiv.symm_apply_apply,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,smul_eq_mul]

theorem ends : ∑ v, 2 * load G a v=∑ p, both a p := by
  rw [← Finset.mul_sum,total,Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.mul_sum]
  simp only [Fintype.sum_bool,both]
  apply Finset.sum_congr rfl
  intro e _
  omega

theorem tight (d : ∀ v, 2 ≤ r (G.label v)) (u : ∀ p, around G a p ≤ both a p) :
    (∀ p, around G a p=both a p) ∧
    (∀ v, 2*load G a v=r (G.label v)*load G a v) := by
  have h (v : V) (_ : v ∈ Finset.univ) :
      2*load G a v ≤ r (G.label v)*load G a v := Nat.mul_le_mul_right _ (d v)
  have e := Finset.sum_le_sum h
  rw [degrees,ends] at e
  have l := le_antisymm (Finset.sum_le_sum (fun p _ => u p)) e
  refine ⟨fun p => (Finset.sum_eq_sum_iff_of_le (fun p _ => u p)).mp l p
    (Finset.mem_univ _),?_⟩
  rw [← degrees,← ends G a] at l
  exact fun v => (Finset.sum_eq_sum_iff_of_le h).mp l.symm v (Finset.mem_univ _)

end Holant.Framework.Sliding
