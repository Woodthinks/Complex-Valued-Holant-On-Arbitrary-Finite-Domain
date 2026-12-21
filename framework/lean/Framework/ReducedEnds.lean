import Framework.PathEnds

/-! Use each component with two data ends once as a new edge. Components with no data ends contribute the free state factor. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.FreeLoops


open scoped Classical
variable {S H E : Type} (p : Ends S H E)

def used (c : Component p) := Nonempty (EndsAt p c)
abbrev Live := {c // used p c}
abbrev Dropped := {c // ¬used p c}
def atEnd (i : S) : Live p := ⟨land p i,⟨i,rfl⟩⟩

def fibers (c : Live p) : {i : S // atEnd p i=c} ≃ EndsAt p c.val where
  toFun i := ⟨i.val,congrArg Subtype.val i.property⟩
  invFun i := ⟨i.val,Subtype.ext i.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype S] [Fintype H] [Fintype E]

def orient (c : Live p) : {i : S // atEnd p i=c} ≃ Bool :=
  (fibers p c).trans (Fintype.equivOfCardEq (by
    have h : 0<Fintype.card (EndsAt p c.val) := Fintype.card_pos_iff.mpr c.property
    rw [Fintype.card_bool]
    exact (dichotomy p _).resolve_left h.ne'))

def reduced : S ≃ Live p × Bool :=
  (Equiv.sigmaFiberEquiv (atEnd p)).symm.trans
    ((Equiv.sigmaCongrRight (orient p)).trans (Equiv.sigmaEquivProd _ _))

theorem location (i : S) : (reduced p i).1=atEnd p i := rfl

omit [Fintype S] [Fintype H] in
theorem small [Fintype (Live p)] [Fintype (Dropped p)] :
    Fintype.card (Live p)+Fintype.card (Dropped p) ≤ Fintype.card E := by
  let _ := Fintype.ofFinite (Component p)
  rw [← Fintype.card_sum]
  exact (Fintype.card_congr (Equiv.sumCompl (used p))).le.trans
    (Fintype.card_le_of_surjective _ Quotient.mk_surjective)

end Holant.Framework.FreeLoops
