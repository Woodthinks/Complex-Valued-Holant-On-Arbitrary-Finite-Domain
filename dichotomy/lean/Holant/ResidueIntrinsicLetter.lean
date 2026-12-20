import Holant.MachineRegisteredReducedPacket
import Holant.MachineRegisteredFaceBasis
import Holant.ResidueIntrinsicLines
import Holant.ClassicalFlat

/-! Integral local operators with prescribed complex lines.  At an
unused slot both words are the identity. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Change.IntrinsicRow
open Matrix Channel Oracle.Chart Oracle.Chart.Intrinsic Quadratic Descent
open scoped Classical MatrixOrder ComplexOrder

variable {X K : Type} [Fintype X] [Nonempty X] [DecidableEq X] [Field K]
  {ν : Place K} {C : Op X} {active : Prop}

structure Entry (ν : Place K) (C : Op X) (active : Prop) where
  Tag : Type
  [fin : Fintype Tag]
  [group : AddCommGroup Tag]
  basis : active → Projective X Tag
  packet : ∀ h : active,(basis h).ReducedPacket ν C

attribute [instance] Entry.fin Entry.group

namespace Entry
variable (E : Entry ν C active)

def Mark (A : Op X) : Prop :=
  (∀ h : active,(E.basis h).OnLine A) ∧ (¬ active → A = 1)

def Legal (A : Matrix X X K) : Prop :=
  ∃ (N : Matrix X X ν.A) (M : Op X),
    N.map ν.reduce = A ∧ N.map ν.A.subtype * C = C * M ∧ E.Mark M

theorem identity : E.Mark 1 := by
  refine ⟨fun h => ?_,fun _ => rfl⟩
  obtain ⟨c,eq⟩ := (E.basis h).zero_line
  have nc : c ≠ 0 := fun z => (E.basis h).nz 0 (eq.trans (by rw [z,zero_smul]))
  exact ⟨0,c⁻¹,by rw [eq,inv_smul_smul₀ nc]⟩

omit [Nonempty X] in
theorem mark_mul {A B : Op X} (ha : E.Mark A) (hb : E.Mark B) : E.Mark (A * B) := by
  constructor
  · intro h
    obtain ⟨a,z,ez⟩ := ha.1 h
    obtain ⟨b,w,ew⟩ := hb.1 h
    obtain ⟨k,_,ek⟩ := (E.basis h).closed a b
    exact ⟨a+b,z*(w*k),by rw [ez,ew,Matrix.smul_mul,Matrix.mul_smul,ek,
      smul_smul w,smul_smul]⟩
  intro off
  rw [ha.2 off,hb.2 off,Matrix.one_mul]

omit [Nonempty X] in
theorem scalar_or_trace {A : Op X} (ha : E.Mark A) (nz : Matrix.trace A ≠ 0) : Scalar A := by
  by_cases h : active
  · obtain ⟨a,z,eq⟩ := ha.1 h
    by_cases e : a = 0
    · obtain ⟨c,hc⟩ := (E.basis h).zero_line
      exact ⟨z*c,by rw [eq,e,hc,smul_smul]⟩
    exact (nz (by rw [eq,Matrix.trace_smul,(E.basis h).off _ e,smul_zero])).elim
  exact ⟨1,(ha.2 h).trans (one_smul _ _).symm⟩

theorem one : E.Legal 1 := by
  refine ⟨1,1,Matrix.map_one _ (map_zero _) (map_one _),?_,E.identity⟩
  rw [Matrix.map_one _ (map_zero _) (map_one _),Matrix.mul_one,Matrix.one_mul]

omit [Nonempty X] in
theorem multiply (A B : Matrix X X K) (ha : E.Legal A) (hb : E.Legal B) : E.Legal (A * B) := by
  obtain ⟨S,M,rfl,hS,p⟩ := ha
  obtain ⟨T,N,rfl,hT,q⟩ := hb
  refine ⟨S*T,M*N,by rw [Matrix.map_mul],?_,E.mark_mul p q⟩
  rw [Matrix.map_mul,Matrix.mul_assoc,hT,← Matrix.mul_assoc,hS,Matrix.mul_assoc]

end Entry

end Holant.Pauli.Change.IntrinsicRow
