import Holant.ClassicalTerminalLineMarginal
import Holant.ClassicalCatalogRelabel

/-! A complete packet fills its matrix sector. A physical catalogue of
orthogonal line projections cannot introduce additional lines inside it. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Conditional
open Matrix Channel
open scoped Classical Kronecker

variable {X I J : Type} [Fintype X] [DecidableEq X] [Fintype I] [Fintype J]
  {P : I → Op X} {Q : J → Op X} {S : Op X}

omit [DecidableEq X] [Fintype I] in
theorem Sectors.tag_of_smul_eq (h : Sectors P) {i j : I} {a b : ℂ}
    (ha : a ≠ 0) (eq : a • P i = b • P j) : i = j := by
  by_contra ne
  have zero := congrArg (fun M : Op X => P i * M) eq
  rw [Matrix.mul_smul,h.idem,Matrix.mul_smul,h.orth _ _ ne,smul_zero] at zero
  exact (smul_ne_zero ha (h.live i)) zero

/-- A matrix-sector guard on a whole line-copy gate guards each line
projection separately. -/
theorem Sectors.lines_supported_of_copy (h : Sectors P) (C : Op X) (idem : C * C = C)
    (guard : (C ⊗ₖ C) * Register.control P P = Register.control P P) :
    ∀ i,C * P i = P i := by
  intro i
  have isolated : Register.control P P * (1 ⊗ₖ P i) = P i ⊗ₖ P i := by
    rw [Register.control,Matrix.sum_mul,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · rw [← Matrix.mul_kronecker_mul,Matrix.mul_one,h.idem]
    · intro j _ ne
      rw [← Matrix.mul_kronecker_mul,Matrix.mul_one,h.orth _ _ ne,Matrix.kronecker_zero]
  have pair : (C * P i) ⊗ₖ (C * P i) = P i ⊗ₖ P i := by
    have eq := congrArg (fun M : Op (X × X) => M * (1 ⊗ₖ P i)) guard
    rw [Matrix.mul_assoc,isolated,← Matrix.mul_kronecker_mul] at eq
    exact eq
  have one : (C * P i) ⊗ₖ P i = P i ⊗ₖ P i := by
    have eq := congrArg (fun M : Op (X × X) => (C ⊗ₖ (1 : Op X)) * M) pair
    rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul,
      Matrix.one_mul,← Matrix.mul_assoc,idem] at eq
    exact eq.symm.trans pair
  have existsEntry : ∃ a b,P i a b ≠ 0 := by
    by_contra empty
    push Not at empty
    exact h.live i (Matrix.ext fun a b => empty a b)
  obtain ⟨a,b,nonzero⟩ := existsEntry
  ext x y
  have eq := congrArg (fun M : Op (X × X) => M (x,a) (y,b)) one
  simp only [Matrix.kronecker_apply] at eq
  exact mul_right_cancel₀ nonzero eq

omit [DecidableEq X] [Fintype J] in
theorem complete_subfamily (actual : Sectors P) (catalogue : Sectors Q)
    (total : ∑ i,P i = S) (supported : ∀ j,S * Q j = Q j)
    (included : ∀ i,∃ j,P i = Q j) :
    ∃ e : I ≃ J,∀ i,P i = Q (e i) := by
  choose f hf using included
  have injective : Function.Injective f := by
    intro i j eq
    by_contra ne
    have same : P i = P j := (hf i).trans ((congrArg Q eq).trans (hf j).symm)
    have zero := actual.orth i j ne
    rw [← same,actual.idem] at zero
    exact actual.live i zero
  have surjective : Function.Surjective f := by
    intro j
    by_contra missing
    have zero : S * Q j = 0 := by
      rw [← total,Matrix.sum_mul]
      apply Finset.sum_eq_zero
      intro i _
      rw [hf i,catalogue.orth _ _ (fun eq => missing ⟨i,eq⟩)]
    exact catalogue.live j ((supported j).symm.trans zero)
  exact ⟨Equiv.ofBijective f ⟨injective,surjective⟩,hf⟩

omit [DecidableEq X] [Fintype J] in
theorem Sectors.restrict_labels (catalogue : Sectors Q) (property : J → Prop) :
    Sectors (fun j : {j // property j} => Q j.val) where
  adj j := catalogue.adj j.val
  idem j := catalogue.idem j.val
  orth i j ne := catalogue.orth i.val j.val (fun eq => ne (Subtype.ext eq))
  live j := catalogue.live j.val

omit [DecidableEq X] in
/-- Within one physical block the catalogue letters are exactly the
packet's numerical lines, with the block tag retained. -/
theorem complete_tagged_packet {K : Type} (tag : J → K) (sector : K)
    (actual : Sectors P) (catalogue : Sectors Q)
    (total : ∑ i,P i = S)
    (supported : ∀ j,tag j = sector → S * Q j = Q j)
    (included : ∀ i,∃ j,tag j = sector ∧ P i = Q j) :
    ∃ e : I ≃ {j // tag j = sector},∀ i,P i = Q (e i).val := by
  let _ : Fintype {j // tag j = sector} := Fintype.ofFinite _
  apply complete_subfamily actual (catalogue.restrict_labels (fun j => tag j = sector)) total
    (fun j => supported j.val j.property)
  intro i
  obtain ⟨j,hj,eq⟩ := included i
  exact ⟨⟨j,hj⟩,eq⟩

end Holant.Pauli.Conditional

namespace Holant.Pauli.Display
open Matrix Channel Conditional
open scoped Classical Kronecker

variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I]
  {J : I → Type} [∀ i,Fintype (J i)] (M : ∀ i,J i → Op X)

def guardedLineTag {K : Type} (branchTag : I → K) (name : Name (flattenedLine M)) : K :=
  branchTag (Classical.choose (named_exists name)).1

omit [DecidableEq X] [Fintype I] [(i : I) → Fintype (J i)] in
theorem guardedLineTag_aligned {K : Type} [Fintype K] {C : K → Op X}
    (lines : ∀ i,Sectors (M i)) (sectors : Sectors C) (branchTag : I → K)
    (supported : ∀ i j,C (branchTag i) * M i j = M i j) (p : Σ i,J i) :
    guardedLineTag M branchTag (flattenedLineName M lines p) = branchTag p.1 := by
  let name := flattenedLineName M lines p
  let q := Classical.choose (named_exists name)
  have same : M q.1 q.2 = M p.1 p.2 := Classical.choose_spec (named_exists name)
  by_contra ne
  have zero := sectors.orth (branchTag q.1) (branchTag p.1) ne
  have fixed : C (branchTag q.1) * (C (branchTag p.1) * M p.1 p.2) = M p.1 p.2 := by
    rw [supported,← same,supported,same]
  rw [← Matrix.mul_assoc,zero,Matrix.zero_mul] at fixed
  exact (lines p.1).live p.2 fixed.symm

omit [DecidableEq X] [Fintype I] [(i : I) → Fintype (J i)] in
theorem guardedLineTag_supported {K : Type} [Fintype K] {C : K → Op X}
    (lines : ∀ i,Sectors (M i)) (sectors : Sectors C) (branchTag : I → K)
    (supported : ∀ i j,C (branchTag i) * M i j = M i j)
    (name : Name (flattenedLine M)) :
    C (guardedLineTag M branchTag name) * named (flattenedLine M) name = named (flattenedLine M) name := by
  obtain ⟨p,eq⟩ := named_exists name
  have same : flattenedLineName M lines p = name := named_injective _ eq
  rw [← same,guardedLineTag_aligned M lines sectors branchTag supported,flattenedLineName_value]
  exact supported p.1 p.2

omit [Fintype I] in
theorem mergedLine_supported_of_copies (lines : ∀ i,Sectors (M i))
    (C : Op X) (idem : C * C = C)
    (guard : ∀ i,(C ⊗ₖ C) * Register.control (M i) (M i) = Register.control (M i) (M i)) :
    ∀ name : Name (flattenedLine M),C * named (flattenedLine M) name = named (flattenedLine M) name := by
  intro name
  obtain ⟨p,eq⟩ := named_exists name
  rw [← eq]
  exact (lines p.1).lines_supported_of_copy C idem (guard p.1) p.2

omit [Fintype I] in
theorem mergedLine_tagged_support {K : Type} (lines : ∀ i,Sectors (M i))
    (branchTag : I → K) (tag : Name (flattenedLine M) → K) (sector : K → Op X)
    (idem : ∀ k,sector k * sector k = sector k)
    (aligned : ∀ p,tag (flattenedLineName M lines p) = branchTag p.1)
    (guard : ∀ i,(sector (branchTag i) ⊗ₖ sector (branchTag i)) *
      Register.control (M i) (M i) = Register.control (M i) (M i)) :
    ∀ name : Name (flattenedLine M),sector (tag name) * named (flattenedLine M) name =
      named (flattenedLine M) name := by
  intro name
  obtain ⟨p,eq⟩ := named_exists name
  have same : flattenedLineName M lines p = name := named_injective _ eq
  rw [← same,aligned,flattenedLineName_value]
  exact (lines p.1).lines_supported_of_copy _ (idem _) (guard p.1) p.2

omit [DecidableEq X] in
theorem Code.complete_packet_catalogue {C D K : Type} [Fintype C] [DecidableEq C]
    [Fintype D] [Fintype K]
    {G : Cook.Directed.Bundle C} {S : Set (Cook.Directed.Gate G D)}
    {place : Cook.Directed.Placement C D X} {packet : K → Op X} {catalogue : I → Op X}
    {support : Op X} (code : Code S place catalogue) (packetSectors : Sectors packet)
    (total : ∑ k,packet k = support) (guard : ∀ i,support * catalogue i = catalogue i)
    (included : ∀ k,∃ i,packet k = catalogue i) :
    ∃ e : K ≃ I,(∀ k,packet k = catalogue (e k)) ∧ Code S place packet := by
  obtain ⟨e,eq⟩ := Conditional.complete_subfamily packetSectors code.sectors total guard included
  refine ⟨e,eq,?_⟩
  have same : catalogue ∘ e = packet := funext fun k => (eq k).symm
  rw [← same]
  exact code.rename e

end Holant.Pauli.Display

namespace Holant.Pauli.MatchedSpace
open Matrix Channel Conditional
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {X : Type} [Fintype X] [DecidableEq X]
  (B : Channel.Blocks X X) (C : Op X)

/-- Guarding a matched state on both copies guards every recovered
left-hand line sector. -/
theorem block_supported_of_guard (hermitian : Cᴴ = C) (idem : C * C = C)
    (guard : (C ⊗ₖ C) * B.rho = B.rho) :
    ∀ i,C * block B i = block B i := by
  have first : (C ⊗ₖ (1 : Op X)) * B.rho = B.rho := by
    calc
      _ = (C ⊗ₖ (1 : Op X)) * ((C ⊗ₖ C) * B.rho) := by rw [guard]
      _ = (C ⊗ₖ C) * B.rho := by
        rw [← Matrix.mul_assoc,← Matrix.mul_kronecker_mul,idem,Matrix.one_mul]
      _ = B.rho := guard
  have leftFixed : C * Channel.left B.rho = Channel.left B.rho := by
    have adj := congrArg Matrix.conjTranspose first
    rw [Matrix.conjTranspose_mul,B.rho_pos.isHermitian.eq] at adj
    have both : Channel.expand C (Channel.left B.rho) = Channel.left B.rho := by
      rw [← Channel.left_expand C (B := (1 : Op X)) (by simp),Channel.expand,first,adj]
    rw [← both,Channel.expand,← Matrix.mul_assoc,← Matrix.mul_assoc,idem]
  let centre := ∑ i,block B i
  have support : SupportOf (Channel.left B.rho) centre := Center.sector_support B
  have leftHermitian : (Channel.left B.rho)ᴴ = Channel.left B.rho :=
    (Channel.left_pos B.rho_pos).isHermitian.eq
  have rightFixed : Channel.left B.rho * C = Channel.left B.rho := by
    have eq := congrArg Matrix.conjTranspose leftFixed
    simpa only [Matrix.conjTranspose_mul,leftHermitian,hermitian] using eq
  have kernel := support.kernel (C - 1) (by rw [Matrix.mul_sub,rightFixed,Matrix.mul_one,sub_self])
  have centreRight : centre * C = centre := by
    rw [Matrix.mul_sub,Matrix.mul_one,sub_eq_zero] at kernel
    exact kernel
  have centreLeft : C * centre = centre := by
    have eq := congrArg Matrix.conjTranspose centreRight
    simpa only [Matrix.conjTranspose_mul,hermitian,support.hermitian] using eq
  intro i
  have fix : centre * block B i = block B i := (Center.sector_list B).sum_fix i
  calc
    C * block B i = C * (centre * block B i) := by rw [fix]
    _ = (C * centre) * block B i := (Matrix.mul_assoc _ _ _).symm
    _ = block B i := by rw [centreLeft,fix]

end Holant.Pauli.MatchedSpace

namespace Holant.Pauli.Slot.Hilbert
open Matrix Channel
open scoped Classical

variable {X A B I J K : Type} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
  [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B]
  [Fintype I] [AddCommGroup I] [Fintype J]
  (U : Matrix X (A × B) ℂ) (T : Projective A I) (Q : J → Op (X × X))
  (tag : J → K) (sector : K)

omit [DecidableEq X] in
theorem packetLine_catalogue_equiv (isometry : Uᴴ * U = 1) (catalogue : Conditional.Sectors Q)
    (supported : ∀ j,tag j = sector → space U * Q j = Q j)
    (included : ∀ i,∃ j,tag j = sector ∧ packetLine U T i = Q j) :
    ∃ e : I ≃ {j // tag j = sector},∀ i,packetLine U T i = Q (e i).val :=
  Conditional.complete_tagged_packet tag sector (packetLine_sectors U T isometry) catalogue
    (packetLine_total U T) supported included

end Holant.Pauli.Slot.Hilbert
