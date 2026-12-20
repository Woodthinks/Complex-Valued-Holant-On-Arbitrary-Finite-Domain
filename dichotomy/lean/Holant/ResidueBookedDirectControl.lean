import Holant.ClassicalHistoryDependentLines
import Holant.ClassicalCatalogRelabel
import Holant.MachineRegisteredDirectMarginal

/-! A controlled copy for every sector gives an unconditional line
catalogue. The first marginal separates lines in distinct sectors. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace Holant.Pauli.Display
open Matrix Cook.Directed Channel Conditional
open scoped Classical ComplexOrder
variable {C D A I : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] [Fintype A] [DecidableEq A] [Fintype I]
  {G : Bundle C} {S : Set (Gate G D)} {P : Placement C D A} {E : I → Op A}
  {J : I → Type} [∀ i,Fintype (J i)] (M : ∀ i,J i → Op (A × A))

omit [Fintype I] [DecidableEq A] [∀ i,Fintype (J i)] in
/-- The block recovered by tracing the line is unique. -/
theorem distinct_line_blocks (sectors : Sectors E) (lines : ∀ i,Sectors (M i))
    (traceEq : ∀ i j,∃ c : ℂ,0 < c ∧ Channel.left (M i j) = c • E i) :
    Function.Injective (flattenedLine M) := by
  rintro ⟨i,j⟩ ⟨k,r⟩ h
  change M i j = M k r at h
  have eq : i = k := by
    obtain ⟨c,hc,h₁⟩ := traceEq i j
    obtain ⟨d,_,h₂⟩ := traceEq k r
    have same := h₁.symm.trans ((congrArg Channel.left h).trans h₂)
    by_contra ne
    have kill := congrArg (fun z => E i * z) same
    simp only [Matrix.mul_smul,sectors.idem,sectors.orth i k ne,smul_zero] at kill
    exact (smul_ne_zero hc.ne' (sectors.live i)) kill
  subst k
  have eq' : j = r := by
    by_contra ne
    have bad := (lines i).orth j r ne
    rw [h,(lines i).idem] at bad
    exact (lines i).live r bad
  subst r
  rfl

theorem Code.of_controlled_lines (H : Physical S) (base : Code S P E)
    (lines : ∀ i,Sectors (M i))
    (traceEq : ∀ i j,∃ c : ℂ,0 < c ∧ Channel.left (M i j) = c • E i)
    (copy : (P.pair ((Physical.matrices P).pair (Physical.matrices P))).Allows S
      (Register.control E (fun i => Register.control (M i) (M i)))) :
    Code S (Physical.matrices P) (flattenedLine M) := by
  have built := (mergedLine_code M H base lines copy).1
  have inj : Function.Injective (flattenedLineName M lines) := by
    intro p q h
    exact distinct_line_blocks M base.sectors lines traceEq (congrArg (named _) h)
  let e := Equiv.ofBijective (flattenedLineName M lines)
    ⟨inj,flattenedLineName_surjective M lines⟩
  exact built.rename e

end Holant.Pauli.Display
