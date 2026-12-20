import Holant.MachineFuseSpots

/-! A propagation seed is witnessed at the point's own incidence and
sector by an occupied local row with no pure partner. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Sites.Selection
open Matrix Channel Cook.Directed Change
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {B : (Σ v,I v) → Type} [∀ p,Fintype (B p)] [∀ p,Nonempty (B p)]
  {N : Sites S I B} (W : N.Selection)
  (f : ∀ v,Config (Local I B v) → ℂ)

theorem starts_at_point (u : W.Point) : W.starts f u ↔
    ∃ (a : W.LabelsAt u.1.1), a u.1.2 = u.2.1 ∧
      ∃ (c : ℂ) (ready : Ready (c • W.ketAt f u.1.1 a)),
        ready.Free ⟨u.1.2,u.2.2⟩ := by
  constructor
  · rintro ⟨v,a,c,ready,⟨i,j⟩,free,rfl⟩
    exact ⟨a,rfl,c,ready,free⟩
  · rintro ⟨a,label,c,ready,free⟩
    refine ⟨u.1.1,a,c,ready,⟨u.1.2,u.2.2⟩,free,?_⟩
    rcases u with ⟨⟨v,i⟩,j,k⟩
    exact congrArg (fun j => (⟨⟨v,i⟩,j,k⟩ : W.Point)) label.symm

end Holant.Pauli.Sites.Selection
