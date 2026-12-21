import Framework.Switch
import Holant.Criterion

/-! Independent signs and state permutations are inherited by every open wiring. Charge conservation is tested on all binary-valued functions of a state. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace Holant.Framework.Signs
open BinaryCode

variable {A I V E B D : Type} [Fintype A] {r : I → ℕ}

structure Fixed (f : (A → D) → ℂ) : Prop where
  even : ∀ x, f x ≠ 0 → ∀ p : D → K, ∑ i, p (x i) = 0
  perm : ∀ σ : Equiv.Perm D, ∀ x, f (σ ∘ x)=f x

theorem equality [DecidableEq D] :
    Fixed (fun x : Fin 2 → D => if x 0=x 1 then (1:ℂ) else 0) := by
  constructor
  · intro x n p
    simp at n
    rw [Fin.sum_univ_two,n,CharTwo.add_self_eq_zero]
  intro σ x
  simp [σ.injective.eq_iff]

variable [Fintype D] [Fintype V] [Fintype E] [DecidableEq E] [Fintype B]

theorem closed (G : Wiring r V E B) (f : (i : I) → (Fin (r i) → D) → ℂ)
    (h : ∀ i, Fixed (f i)) : Fixed (G.eval f) := by
  constructor
  · intro x m p
    obtain ⟨u,t⟩ := term_exists G f m
    let g := Sum.elim (fun a : E × Bool => p (u a.1)) (p ∘ x)
    have e := G.pin.sum_comp g
    rw [Fintype.sum_sigma,Fintype.sum_sum_type,Fintype.sum_prod_type] at e
    have a v : (∑ j, g (G.pin ⟨v,j⟩))=0 := by
      have k (w) : g w=p (Sum.elim (fun a : E × Bool => u a.1) x w) := by cases w <;> rfl
      simp only [k]
      exact (h _).even _ (t v) p
    have b i : (∑ j, g (.inl (i,j)))=0 := by
      rw [Fintype.sum_bool]
      exact CharTwo.add_self_eq_zero _
    rw [Fintype.sum_eq_zero _ a,Fintype.sum_eq_zero _ b,zero_add] at e
    exact e.symm
  intro σ x
  symm
  apply Fintype.sum_equiv ((Equiv.refl E).arrowCongr σ)
  intro u
  refine Finset.prod_congr rfl fun v _ => ?_
  change _=f _ (G.port (σ ∘ u) (σ ∘ x) v)
  rw [port_map,(h _).perm]

variable [DecidableEq D] {F : Alphabet D}

theorem output (h : ∀ i, Fixed (F.entry i)) (G : Diagram F B) : Fixed G.eval := by
  apply closed
  rintro (_|i)
  · exact equality
  exact h _

end Holant.Framework.Signs
