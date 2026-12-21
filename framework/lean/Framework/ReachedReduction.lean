import Framework.OnlyCore
import Framework.ScalarExit

/-! One orthogonal embedding realizes the reached quotient simultaneously on all branching inputs. The proof uses only vertex and edge expansions and also treats arbitrarily long binary paths and self-loops. -/
set_option autoImplicit false
set_option maxHeartbeats 1240000
noncomputable section
namespace Holant.Framework.Reached
open Matrix Bond Structure Sliding Module Incidence
variable {I D : Type} [Fintype D] [DecidableEq D] {r : I → ℕ}
variable (f : (i : I) → Tensor D (r i))
variable {n : ℕ} (u : Frame (reachable f) n)

theorem preserved : Preserves f n u.H := by
  intro V E _ _ _ G k
  rw [expand G f u,Fintype.sum_eq_single (fun _ => .inl true)]
  · exact primary G f u
  intro c m
  by_contra z
  apply m
  apply forced G c k
  intro v
  let U (i : Fin (r (G.label v))) := boundary u c (ports G ⟨v,i⟩)
  have a (i) : Fits u.A (palette G c v i) (U i) := u.tags _ _
  have q := present G f u c z v
  by_cases e : r (G.label v)=2
  · exact pair_charge u _ e _ U a
      (keeps u f (invariant f) _ ⟨G.label v,e,.inl rfl⟩)
      (keeps u f (invariant f) _ ⟨G.label v,e,.inr rfl⟩) q
  have h : 3 ≤ r (G.label v) := by have := k.1 v;omega
  exact branch_charge u _ U _ a
    (fun i y => seeded f ⟨G.label v,h,i,y,rfl⟩) q

theorem quotient :
    ∃ m ≤ finrank ℂ (reachable f), ∃ p : Frame (reachable f) m, Preserves f m p.H := by
  obtain ⟨m,e,⟨p⟩⟩ := available (reachable f)
  exact ⟨m,e,p,preserved f p⟩

theorem descent (h : reachable f≠⊤) :
    ∃ m < Fintype.card D, ∃ Y : Matrix D (Fin m) ℂ, Yᵀ*Y=1 ∧ Preserves f m Y := by
  obtain ⟨m,e,p,k⟩ := quotient f
  have t := Submodule.finrank_lt h
  rw [finrank_pi] at t
  exact ⟨m,lt_of_le_of_lt e t,p.H,p.orth,k⟩

end Holant.Framework.Reached
