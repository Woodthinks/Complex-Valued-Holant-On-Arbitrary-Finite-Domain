import Framework.CentralQuotient
import Framework.Projection

/-! For two states, the quotient by the central signs is exactly the concrete list of projective unit directions. With no singular direction the lift reflects the inclusion order on least binary systems. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace Holant.Framework.Lifts
open Matrix Structure

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
variable (S : Systems.Projective D) (p : (Rows.directions S.val).Finite)

theorem central_signs (d : Fintype.card D=2) (A : group S p) :
    A ∈ scalars S p ↔ A.val.val=1 ∨ A.val.val= -1 := by
  rw [show scalars S p=(action S p).ker from (kernel S p).symm,MonoidHom.mem_ker,
    ← map_one (action S p),eq_iff,signs d]
  change (A.val.val=1 ∨ -A.val.val=1) ↔ _
  rw [neg_eq_iff_eq_neg]

theorem quotient_equality (A B : group S p) :
    (QuotientGroup.mk A : group S p ⧸ scalars S p)=QuotientGroup.mk B ↔
      scalarOrbit A.val.val=scalarOrbit B.val.val := by
  rw [QuotientGroup.eq,show scalars S p=(action S p).ker from (kernel S p).symm,
    MonoidHom.mem_ker,map_mul,map_inv,inv_mul_eq_one,eq_iff]

def classes : (group S p ⧸ scalars S p) ≃ Rows.directions S.val := by
  let h : group S p → Rows.directions S.val :=
    fun A => ⟨scalarOrbit A.val.val,_,⟨A.property,unit _⟩,rfl⟩
  let f : (group S p ⧸ scalars S p) → Rows.directions S.val := Quotient.lift h
    (fun X Y m => Subtype.ext ((quotient_equality S p X Y).mp (Quotient.sound m)))
  apply Equiv.ofBijective f
  constructor
  · intro x y
    induction x,y using Quotient.inductionOn₂ with
    | _ A B => exact fun e => (quotient_equality S p A B).mpr (congrArg Subtype.val e)
  intro t
  have e := (all_directions S).symm.subset t.property
  obtain ⟨A,m,k⟩ := e
  exact ⟨QuotientGroup.mk (⟨A,m⟩ : group S p),Subtype.ext k⟩

theorem representative (A : group S p) :
    (classes S p (QuotientGroup.mk A)).val=scalarOrbit A.val.val := rfl

theorem reflects {T : Systems.Projective D} (u : ∀ M ∈ S.val, M≠0 → IsUnit M) :
    S≤T ↔ lift S ≤ lift T := by
  constructor
  · exact fun h _ m => h m
  intro k M m
  change M ∈ T.val
  rw [← T.property.2]
  by_cases n : M=0
  · exact ⟨1,T.val.one_mem,0,by rw [zero_smul,n]⟩
  obtain ⟨A,t⟩ := normalize M (u _ m n)
  obtain ⟨c,_,e⟩ := scalarOrbit_eq_iff.mp t
  have a : A ∈ lift S := by
    rw [contains,← S.property.2]
    exact ⟨_,m,c,e.symm⟩
  obtain ⟨b,_,w⟩ := scalarOrbit_eq_iff.mp t.symm
  exact ⟨A.val,k a,b,w.symm⟩

theorem least {C E : Systems.Binary D}
    (u : ∀ M ∈ Systems.binaries C.val, M≠0 → IsUnit M) :
    C≤E ↔ lift (Systems.project C.val) ≤ lift (Systems.project E.val) := by
  rw [← reflects _ u]
  exact (Systems.binaryIso D).map_rel_iff.symm

end Holant.Framework.Lifts
