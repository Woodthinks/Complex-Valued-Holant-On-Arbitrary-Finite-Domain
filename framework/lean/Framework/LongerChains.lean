import Framework.JordanSteps

/-! The preimage construction increases every chain length by one. Additional kernel basis vectors give exactly the singleton chains. -/
set_option autoImplicit false
set_option maxHeartbeats 1140000
noncomputable section
namespace Holant.Framework.Sliding

variable {D : Type} (J : Chains D) (U : Type)

abbrev Top := {x // J.a x=J.w x}

def next (x : D) : D ⊕ Top J ⊕ U :=
  if h : J.a x=J.w x then .inr (.inl ⟨x,h⟩) else .inl (J.up x)

def grow : Chains (D ⊕ Top J ⊕ U) where
  a := Sum.elim J.a (Sum.elim (fun x => J.a x.val + 1) (fun _ => 0))
  w := Sum.elim (fun x => J.w x+1) (Sum.elim (fun x => J.a x.val + 1) (fun _ => 0))
  up := Sum.elim (next J U) (fun x => .inr x)
  down := Sum.elim (fun x => .inl (J.down x)) (Sum.elim
    (fun x => .inl x.val) (fun z => .inr (.inr z)))
  bounded x := by
    rcases x with t|t|t
    · exact (J.bounded t).trans (Nat.le_succ _)
    · exact le_rfl
    · exact le_rfl
  step x h := by
    rcases x with t|t|t <;> simp only [Sum.elim_inl,Sum.elim_inr] at h ⊢
    · unfold next
      split
      · rename_i z
        simp [z]
      rename_i z
      have k := J.bounded t
      obtain ⟨e,r,p⟩ := J.step t (by omega)
      simp [e,r,p]
    · omega
    · omega
  before x h := by
    rcases x with t|t|t <;> simp only [Sum.elim_inl,Sum.elim_inr] at h ⊢
    · obtain ⟨e,r,p⟩ := J.before t h
      have k := J.bounded t
      have n : J.a (J.down t)≠J.w t := by omega
      simp [next,e,r,p,n]
    · simp [next,t.property]
    · omega

end Holant.Framework.Sliding
