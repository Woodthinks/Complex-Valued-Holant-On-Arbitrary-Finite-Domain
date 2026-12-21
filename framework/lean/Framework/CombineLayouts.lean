import Framework.EraseEvaluation

/-! A data wiring and an auxiliary wiring on the same vertices combine by concatenating their ordered port lists. The common coloring survives and the data edges return after erasure. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Plans


variable {I V E J D : Type} {r t : I → ℕ} {l : V → I}
variable (p : Layout r l E) (q : Layout t l J)

def combine : Layout (r+t) l (E ⊕ J) :=
  (separate r t l).symm.trans ((Equiv.sumCongr p q).trans (Equiv.sumProdDistrib E J Bool).symm)

theorem occupied_combine (i : Slots r l) :
    occupied (combine p q) i=(Sum.inl (p i).1,(p i).2) := by
  simp only [occupied,combine,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

theorem vacant_combine (i : Slots t l) :
    vacant (combine p q) i=(Sum.inr (q i).1,(q i).2) := by
  simp only [vacant,combine,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

theorem both {s : V → Bool} (h : Colored p s) (k : Colored q s) :
    Colored (combine p q) s := by
  intro i
  obtain ⟨j,rfl⟩ := (separate r t l).surjective i
  cases j with
  | inl j =>
    change s j.1=(occupied (combine p q) j).2
    rw [occupied_combine]; exact h _
  | inr j =>
    change s j.1=(vacant (combine p q) j).2
    rw [vacant_combine]; exact k _

def flag : E ⊕ J → Bool := Sum.elim (fun _ => true) (fun _ => false)

theorem clean : Compatible (combine p q) flag := by
  constructor
  · intro i; rw [occupied_combine]; rfl
  intro i; rw [vacant_combine]; rfl

def retain : E ≃ Used (flag (E := E) (J := J)) := Equiv.ofBijective
  (fun i => ⟨Sum.inl i,rfl⟩) (by
    constructor
    · intro x y h; exact Sum.inl.inj (congrArg Subtype.val h)
    rintro ⟨i,h⟩
    cases i with
    | inl j => exact ⟨j,rfl⟩
    | inr j => cases h)

theorem retained (i : Slots r l) :
    (erase (clean p q) i).1=retain (p i).1 :=
  Subtype.ext (congrArg Prod.fst (occupied_combine p q i))

end Holant.Framework.Plans
