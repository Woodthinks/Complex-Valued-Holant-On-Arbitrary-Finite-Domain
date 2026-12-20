import Holant.MachineTerminalBlockFactors

/-! Reindex one integral tensor by a residual word and its disjoint
pairs before reducing all factors at the same place. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration.Rigid.Pieces
open Matrix Descent
open scoped Classical

variable {k J R Z : Type} [Field k] [Fintype J] [DecidableEq J]
  {X Y : J → Type} (ν : Place k)

theorem physical_block_of_fill (z : Z → ν.A) (r : Z → R)
    (l : Z → ∀ i,Y i) (u : Z → ∀ i,X i)
    (fill : R → (∀ i,Y i) → (∀ i,X i) → Z)
    (restore : ∀ t,fill (r t) (l t) (u t) = t)
    (keep : ∀ a b c,r (fill a b c) = a)
    (left : ∀ a b c i,l (fill a b c) i = b i)
    (right : ∀ a b c i,u (fill a b c) i = c i)
    (f : R → ℂ) (M : Matrices ℂ X Y) (w : ℂ) (nw : w ≠ 0)
    (formula : ∀ t,ν.A.subtype (z t) = w * f (r t) * ∏ i,M i (l t i) (u t i))
    (live : ∃ t,ν.reduce (z t) ≠ 0) :
    ∃ (g : R → ν.A) (N : Matrices ν.A X Y),
      (∀ t,ν.reduce (z t) = ν.reduce (g (r t)) * ∏ i,(N i).map ν.reduce (l t i) (u t i)) ∧
      (∃ c : ℂ,c ≠ 0 ∧ ν.A.subtype ∘ g = c • f) ∧
      (∀ i,∃ c : ℂ,(N i).map ν.A.subtype = c • M i) ∧
      ∀ i,(N i).map ν.reduce ≠ 0 := by
  let table : Data ν.A R X Y := fun a b c => z (fill a c b)
  have factor : Factor ν.A.subtype table (fun a => w * f a) M := by
    intro a b c
    unfold table
    rw [formula,keep]
    simp only [left,right]
    rfl
  obtain ⟨t,ht⟩ := live
  have nonzero : ν.reduce (table (r t) (u t) (l t)) ≠ 0 := by
    unfold table
    rw [restore]
    exact ht
  obtain ⟨g,N,eq,⟨c,hc,source⟩,pairs,nz⟩ :=
    factor.physical_block ν table (fun a => w * f a) M (r t) (u t) (l t) nonzero
  refine ⟨g,N,?_,⟨c*w,mul_ne_zero hc nw,?_⟩,pairs,nz⟩
  · intro a
    have h := eq (r a) (u a) (l a)
    unfold table at h
    rw [restore] at h
    exact h
  · rw [source]
    funext a
    exact (mul_assoc c w (f a)).symm
end Holant.Channel.Filtration.Rigid.Pieces
