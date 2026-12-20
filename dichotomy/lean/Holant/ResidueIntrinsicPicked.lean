import Holant.ResidueIntrinsicEntry

/-! Selection at a position is independent of the unused chart data. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Change.IntrinsicRow
open Matrix Channel Oracle.Chart Oracle.Chart.Intrinsic Quadratic Descent
open scoped Classical MatrixOrder ComplexOrder

variable {X K : Type} [Fintype X] [Nonempty X] [DecidableEq X] [Field K]
  {ν : Place K} {C : Op X} {active : Prop}


namespace Entry

omit [Nonempty X] in
theorem taken {F : Op X} {G : Type} [Fintype G] [AddCommGroup G]
    {line : Matrix (X × X) (X × X) K → Prop} (T : Projective X G)
    (h : active) (eq : C = F)
    (read : ∃ R : T.ReducedPacket ν F,∀ P,
      (∃ a,Seed.projector ((R.U a).map ν.reduce) ((R.V a).map ν.reduce) = P) ↔ line P) :
    ∃ E : Entry ν C active,(∀ A,E.Mark A → T.OnLine A) ∧ ∀ P,
      (∃ a,Seed.projector ((E.U a).map ν.reduce) ((E.V a).map ν.reduce) = P) ↔ line P := by
  subst C
  obtain ⟨R,proj⟩ := read
  let E : Entry ν F active :=
    { Tag := G, fin := inferInstance, group := inferInstance, basis := fun _ => T,
      packet := fun _ => R }
  refine ⟨E,fun _ ok => ok.1 h,fun P => ?_⟩
  simp only [U,V,dite_eq_left h]
  exact proj P

def unused (ν : Place K) (C : Op X) (h : ¬ active) : Entry ν C active :=
  { Tag := Fin 1, fin := inferInstance, group := inferInstance,
    basis := fun a => (h a).elim, packet := fun a => (h a).elim }

end Entry

end Holant.Pauli.Change.IntrinsicRow
