import Holant.ClassicalJoin
import Holant.ClassicalConditionalGate
import Holant.ClassicalProbes
import Holant.MachineFuseJoin
import Holant.ClassicalDistinct
import Holant.ClassicalBranches

/-! A history-controlled family of line copy gates can be made into one
unconditional physical code whose labels contain both the history sector
and the line within that sector. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace Holant.Pauli.Display
open Matrix Channel Cook.Directed Conditional
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {C D A X I : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
  [Fintype I] {G : Bundle C} {S : Set (Gate G D)}
  {P : Placement C D A} {Q : Placement C D X} {E : I → Op A}
  {J : I → Type} [∀ i,Fintype (J i)] (M : ∀ i,J i → Op X)

def taggedLine (p : Σ i,J i) : Op (A × X) := E p.1 ⊗ₖ M p.1 p.2

omit [DecidableEq A] [DecidableEq X] [Fintype I] [(i : I) → Fintype (J i)] in
theorem taggedLine_sectors (h : Sectors E) (lines : ∀ i,Sectors (M i)) :
    Sectors (taggedLine (E := E) M) where
  adj p := by rw [taggedLine,Matrix.conjTranspose_kronecker,h.adj,(lines p.1).adj]
  idem p := by rw [taggedLine,← Matrix.mul_kronecker_mul,h.idem,(lines p.1).idem]
  orth p q ne := by
    rcases p with ⟨i,u⟩
    rcases q with ⟨j,v⟩
    rw [taggedLine,taggedLine,← Matrix.mul_kronecker_mul]
    by_cases same : i = j
    · subst j
      have different : u ≠ v := fun eq => ne (by subst v; rfl)
      rw [(lines i).orth _ _ different,Matrix.kronecker_zero]
    · rw [h.orth _ _ same,Matrix.zero_kronecker]
  live p := Register.kronecker_ne (h.live p.1) ((lines p.1).live p.2)

/-- The code keeps the old sector tag and all line names belonging to
that tag. The physical copy gate uses the same conditional branches. -/
theorem taggedLine_code (H : Physical S) (h : Code S P E)
    (lines : ∀ i,Sectors (M i))
    (copy : (P.pair (Q.pair Q)).Allows S
      (Register.control E (fun i => Register.control (M i) (M i)))) :
    Code S (P.pair Q) (taggedLine (E := E) M) := by
  refine ⟨taggedLine_sectors M h.sectors lines,?_⟩
  have source := fiber H h.sectors h.copy copy
  have grouped := (assoc P P (Q.pair Q)).move source
  have moved := (interleave P Q P Q).move grouped
  refine Eq.mp (congrArg (((P.pair Q).pair (P.pair Q)).Allows S) ?_) moved
  ext ⟨⟨a,b⟩,⟨c,d⟩⟩ ⟨⟨a',b'⟩,⟨c',d'⟩⟩
  change Register.control E (fun i => E i ⊗ₖ Register.control (M i) (M i))
    (a,(c,(b,d))) (a',(c',(b',d'))) = _
  simp only [Register.control,taggedLine,Fintype.sum_sigma,Matrix.sum_apply,
    Matrix.kronecker_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- On pairwise orthogonal input sectors a positive weight can be removed
by taking the support of the controlled projection. -/
private theorem unweight_control (H : Physical S) (h : Sectors E) (V : I → Op X)
    (adj : ∀ i,(V i)ᴴ = V i) (idem : ∀ i,V i * V i = V i) (live : ∀ i,V i ≠ 0)
    (weight : I → ℂ) (positive : ∀ i,0 < weight i)
    (gate : (P.pair Q).Allows S (Register.control E (fun i => weight i • V i))) :
    (P.pair Q).Allows S (Register.control E V) := by
  let U (i : I) := E i ⊗ₖ V i
  have sectors : Sectors U := {
    adj i := by simp only [U,Matrix.conjTranspose_kronecker,h.adj,adj]
    idem i := by simp only [U,← Matrix.mul_kronecker_mul,h.idem,idem]
    orth i j ne := by
      simp only [U,← Matrix.mul_kronecker_mul,h.orth i j ne,Matrix.zero_kronecker]
    live i := Register.kronecker_ne (h.live i) (live i) }
  have weighted : (P.pair Q).Allows S (diag U weight) := by
    simpa only [diag,Register.control,U,Matrix.kronecker_smul] using gate
  have power := H.supported_power (diag_pos sectors (fun i => (positive i).le)) weighted 0
  rw [diag_zero sectors positive,diag_one] at power
  exact power

/-- A rank-one line carries its original history sector as a physically
readable tag. -/
theorem taggedLine_reads_sector (H : Physical S) (h : Code S P E)
    (lines : ∀ i,Sectors (M i))
    (copy : (P.pair (Q.pair Q)).Allows S
      (Register.control E (fun i => Register.control (M i) (M i))))
    (traceOne : ∀ i j,trace (M i j) = 1) :
    Reads S (P.pair Q) (taggedLine (E := E) M) P E Sigma.fst := by
  let code := taggedLine_code M H h lines copy
  have observed := ((assoc (P.pair Q) P Q).move code.copy).left
  rw [Conditional.control_left] at observed
  simpa only [Reads,taggedLine,Channel.left_tensor,traceOne,one_smul] using observed

theorem taggedLine_reads_block {Y K : Type} [Fintype Y] [DecidableEq Y] [Fintype K]
    {R : Placement C D Y} {F : K → Op Y} (H : Physical S) (h : Code S P E)
    (lines : ∀ i,Sectors (M i))
    (copy : (P.pair (Q.pair Q)).Allows S
      (Register.control E (fun i => Register.control (M i) (M i))))
    (traceOne : ∀ i j,trace (M i j) = 1)
    (block : I → K) (read : Reads S P E R F block) :
    Reads S (P.pair Q) (taggedLine (E := E) M) R F (block ∘ Sigma.fst) :=
  (taggedLine_reads_sector M H h lines copy traceOne).control
    (R := R) (U := fun i => F (block i)) H h read

/-- The block tag can be read even when other history branches contain
higher-rank line sectors: the supported power removes their positive
trace multiplicities. -/
theorem taggedLine_reads_sector_general (H : Physical S) (h : Code S P E)
    (lines : ∀ i,Sectors (M i))
    (copy : (P.pair (Q.pair Q)).Allows S
      (Register.control E (fun i => Register.control (M i) (M i)))) :
    Reads S (P.pair Q) (taggedLine (E := E) M) P E Sigma.fst := by
  let code := taggedLine_code M H h lines copy
  have observed := ((assoc (P.pair Q) P Q).move code.copy).left
  rw [Conditional.control_left] at observed
  refine unweight_control H code.sectors (fun p => E p.1) (fun p => h.sectors.adj p.1)
    (fun p => h.sectors.idem p.1) (fun p => h.sectors.live p.1)
    (fun p => trace (M p.1 p.2)) (fun p => (lines p.1).strict p.2) ?_
  simpa only [taggedLine,Channel.left_tensor] using observed

theorem taggedLine_reads_block_general {Y K : Type} [Fintype Y] [DecidableEq Y] [Fintype K]
    {R : Placement C D Y} {F : K → Op Y} (H : Physical S) (h : Code S P E)
    (lines : ∀ i,Sectors (M i))
    (copy : (P.pair (Q.pair Q)).Allows S
      (Register.control E (fun i => Register.control (M i) (M i))))
    (block : I → K) (read : Reads S P E R F block) :
    Reads S (P.pair Q) (taggedLine (E := E) M) R F (block ∘ Sigma.fst) :=
  (taggedLine_reads_sector_general M H h lines copy).control
    (R := R) (U := fun i => F (block i)) H h read

def flattenedLine (p : Σ i,J i) : Op X := M p.1 p.2

def flattenedLineName (lines : ∀ i,Sectors (M i)) (p : Σ i,J i) :
    Name (flattenedLine M) :=
  ⟨⟨flattenedLine M p,⟨p,rfl⟩⟩,(lines p.1).live p.2⟩

omit [DecidableEq X] [Fintype I] [(i : I) → Fintype (J i)] in
theorem flattenedLineName_value (lines : ∀ i,Sectors (M i)) (p : Σ i,J i) :
    named (flattenedLine M) (flattenedLineName M lines p) = M p.1 p.2 := rfl

omit [DecidableEq X] [Fintype I] [(i : I) → Fintype (J i)] in
theorem flattenedLineName_surjective (lines : ∀ i,Sectors (M i)) :
    Function.Surjective (flattenedLineName M lines) := by
  intro name
  obtain ⟨p,eq⟩ := named_exists name
  exact ⟨p,named_injective _ eq⟩

theorem taggedLine_reads_raw (H : Physical S) (h : Code S P E)
    (lines : ∀ i,Sectors (M i))
    (copy : (P.pair (Q.pair Q)).Allows S
      (Register.control E (fun i => Register.control (M i) (M i)))) :
    ((P.pair Q).pair Q).Allows S
      (Register.control (taggedLine (E := E) M) (flattenedLine M)) := by
  let code := taggedLine_code M H h lines copy
  have swapped := ((same (P.pair Q)).parallel (swap Q P)).move code.copy
  rw [Conditional.control_move] at swapped
  have observed := ((assoc (P.pair Q) Q P).move swapped).left
  rw [Conditional.control_left] at observed
  have flip (p : Σ i,J i) :
      (taggedLine (E := E) M p).submatrix (Equiv.prodComm X A) (Equiv.prodComm X A) =
        flattenedLine M p ⊗ₖ E p.1 := by
    ext ⟨x,a⟩ ⟨y,b⟩
    exact mul_comm (E p.1 a b) (M p.1 p.2 x y)
  refine unweight_control H code.sectors (flattenedLine M) (fun p => (lines p.1).adj p.2)
    (fun p => (lines p.1).idem p.2) (fun p => (lines p.1).live p.2)
    (fun p => trace (E p.1)) (fun p => h.sectors.strict p.1) ?_
  simpa only [flip,Channel.left_tensor] using observed

/-- Forget the history component after extracting the line projections.
Identical lines from different history branches receive one physical name. -/
theorem mergedLine_code (H : Physical S) (h : Code S P E)
    (lines : ∀ i,Sectors (M i))
    (copy : (P.pair (Q.pair Q)).Allows S
      (Register.control E (fun i => Register.control (M i) (M i)))) :
    Code S Q (named (flattenedLine M)) ∧
    Reads S (P.pair Q) (taggedLine (E := E) M) Q (named (flattenedLine M))
      (flattenedLineName M lines) := by
  have sectors := taggedLine_sectors M h.sectors lines
  have raw := taggedLine_reads_raw M H h lines copy
  have copied := Conditional.copied H sectors
    (fun p => (lines p.1).positive p.2) (fun p => (lines p.1).idem p.2) raw
  exact ⟨⟨copied.sectors,copied.equality⟩,raw⟩

/-- A physical line reads its block tag when its first matrix marginal is
a positive multiple of that block. -/
theorem Code.reads_marginal {K : Type} [Fintype K] {E₀ : K → Op X} {L : I → Op (X × X)} (H : Physical S)
    (lineCode : Code S (Physical.matrices Q) L)
    (blockCode : Code S Q E₀) (tag : I → K) (weight : I → ℂ)
    (positive : ∀ i,0 < weight i)
    (marginal : ∀ i,Channel.left (L i) = weight i • E₀ (tag i)) :
    Reads S (Physical.matrices Q) L Q E₀ tag := by
  have raw := ((assoc (Physical.matrices Q) Q Q.dual).move lineCode.copy).left
  rw [Conditional.control_left] at raw
  refine unweight_control H lineCode.sectors (fun i => E₀ (tag i))
    (fun i => blockCode.sectors.adj (tag i)) (fun i => blockCode.sectors.idem (tag i))
    (fun i => blockCode.sectors.live (tag i)) weight positive ?_
  simpa only [marginal] using raw

end Holant.Pauli.Display

namespace Holant.Pauli.History
open Matrix Channel Cook.Directed Conditional Display
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {C D X I : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] [Fintype X] [DecidableEq X] [Fintype I]
  {G : Bundle C} {S : Set (Gate G D)} {Q : Placement C D X} {F : I → Op X}
  (H : Physical S) (h k : History S)
include H

theorem controlled_branches_pass {Y : Type} [Fintype Y] [DecidableEq Y]
    {R : Placement C D Y} {T : Op (X × Y)} (seen : h.Has (Q.pair R) T) :
    ∃ W : h.J → Op (X × Y),
      (h.P.pair (Q.pair R)).Allows S (Register.control h.E W) ∧ W h.val = T ∧
      ∀ j,Reader.Pass (W j) := by
  obtain ⟨W,gate,selected⟩ := seen
  exact ⟨W,gate,selected,fun j => Conditional.selected H h.code.sectors h.code.copy gate j⟩

theorem controlled_branch_squares {Y : Type} [Fintype Y] [DecidableEq Y]
    {R : Placement C D Y} {T : Op (X × Y)} (seen : h.Has (Q.pair R) T) :
    ∃ W : h.J → Op (X × Y),
      (h.P.pair (Q.pair R)).Allows S (Register.control h.E W) ∧ W h.val = T ∧
      (h.P.pair (Q.pair R)).Allows S (Register.control h.E (fun j => W j * (W j)ᴴ)) ∧
      ∀ j,W j * (W j)ᴴ = 0 ∨
        ∃ c : ℂ,c ≠ 0 ∧ Matched (c • (W j * (W j)ᴴ)) := by
  obtain ⟨W,gate,selected,_⟩ := controlled_branches_pass H h seen
  have square := gate.mul (gate.adjoint H.adjoint)
  rw [Register.control_adj _ _ h.code.sectors.adj,h.code.sectors.mul] at square
  refine ⟨W,gate,selected,square,fun j => ?_⟩
  by_cases zero : W j * (W j)ᴴ = 0
  · exact .inl zero
  · right
    exact Conditional.selected H h.code.sectors h.code.copy square j
      (Matrix.posSemidef_self_mul_conjTranspose _) zero

/-- Every nonzero history branch has its own matched block model, while
the selected branch remains the original physical packet. -/
theorem controlled_branch_blocks {Y : Type} [Fintype Y] [DecidableEq Y]
    {R : Placement C D Y} {T : Op (X × Y)} (seen : h.Has (Q.pair R) T) :
    ∃ W : h.J → Op (X × Y),
      (h.P.pair (Q.pair R)).Allows S (Register.control h.E W) ∧ W h.val = T ∧
      (h.P.pair (Q.pair R)).Allows S (Register.control h.E (fun j => W j * (W j)ᴴ)) ∧
      ∀ j,W j * (W j)ᴴ = 0 ∨
        ∃ (c : ℂ) (B : Channel.Blocks X Y),c ≠ 0 ∧ B.rho = c • (W j * (W j)ᴴ) := by
  obtain ⟨W,gate,selected,square,branches⟩ := controlled_branch_squares H h seen
  refine ⟨W,gate,selected,square,fun j => ?_⟩
  rcases branches j with zero|⟨c,hc,B,e⟩
  · exact .inl zero
  · exact .inr ⟨c,B,hc,e⟩

/-- Apply the physically read sector projector on both sides of every
history branch before recovering its matched blocks. -/
theorem guarded_branch_squares {K : Type} [Fintype K]
    {C₀ : K → Op X} (sectors : Sectors C₀) (origin : h.J → K)
    (guardRead : Reads S h.P h.E Q C₀ origin) {T : Op (X × X)}
    (seen : h.Has (Q.pair Q) T) (targetSquare : T * Tᴴ = T)
    (targetGuard : (C₀ (origin h.val) ⊗ₖ C₀ (origin h.val)) * T *
      (C₀ (origin h.val) ⊗ₖ C₀ (origin h.val)) = T) :
    ∃ W : h.J → Op (X × X),
      (h.P.pair (Q.pair Q)).Allows S (Register.control h.E W) ∧ W h.val = T ∧
      (∀ j,(W j).PosSemidef) ∧
      (∀ j,(C₀ (origin j) ⊗ₖ C₀ (origin j)) * W j = W j) ∧
      ∀ j,W j = 0 ∨ ∃ (c : ℂ) (B : Channel.Blocks X X),c ≠ 0 ∧ B.rho = c • W j := by
  obtain ⟨V,gate,selected⟩ := seen
  let B (j : h.J) := C₀ (origin j) ⊗ₖ C₀ (origin j)
  let W (j : h.J) := B j * (V j * (V j)ᴴ) * B j
  have bstar (j : h.J) : (B j)ᴴ = B j := by
    simp only [B,Matrix.conjTranspose_kronecker,sectors.adj]
  have bidem (j : h.J) : B j * B j = B j := by
    simp only [B,← Matrix.mul_kronecker_mul,sectors.idem]
  have guards : (h.P.pair (Q.pair Q)).Allows S (Register.control h.E B) :=
    guardRead.pair H h.code guardRead
  have square := gate.mul (gate.adjoint H.adjoint)
  rw [Register.control_adj _ _ h.code.sectors.adj,h.code.sectors.mul] at square
  have controlled := (guards.mul square).mul guards
  rw [h.code.sectors.mul,h.code.sectors.mul] at controlled
  have positive (j : h.J) : (W j).PosSemidef := by
    have hp := Matrix.posSemidef_self_mul_conjTranspose (B j * V j)
    simpa [W,Matrix.conjTranspose_mul,bstar,Matrix.mul_assoc] using hp
  refine ⟨W,controlled,?_,positive,?_,?_⟩
  · simpa [W,B,selected,targetSquare] using targetGuard
  · intro j
    change B j * W j = W j
    simp only [W,← Matrix.mul_assoc,bidem]
  · intro j
    by_cases zero : W j = 0
    · exact .inl zero
    · right
      obtain ⟨c,hc,B',eq⟩ := Conditional.selected H h.code.sectors h.code.copy controlled j (positive j) zero
      exact ⟨c,B',hc,eq⟩

theorem join_reads_left : Reads S (h.join k).P (h.join k).E h.P h.E Prod.fst :=
  Display.keep_left H k.code h.code.copy

omit [Fintype I] in
/-- Extending a history retains a physical read of every earlier sector
tag, including the terminal physical block tag. -/
theorem join_preserves_read (label : h.J → I) (read : Reads S h.P h.E Q F label) :
    Reads S (h.join k).P (h.join k).E Q F (label ∘ Prod.fst) :=
  (join_reads_left H h k).control (R := Q) (U := fun j => F (label j)) H h.code read

end Holant.Pauli.History
