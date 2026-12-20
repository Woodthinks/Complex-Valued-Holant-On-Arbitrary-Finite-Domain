import Holant.MachineRegisteredPhysicalLines
import Holant.ClassicalCatalogRelabel
import Holant.MachineRegisteredDirectLine

/-! Identify the actual tape order of terminal line names with the
dependent sum of the packets of the nonzero physical blocks. Each
packet keeps its original order. In particular a comparison against
the physical sector is just the first projection of this sum. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section

namespace Holant.Channel.Filtration.Data.TerminalLineAlphabet
open Matrix Oracle Oracle.Book Oracle.Routing ClassicalSum
open scoped Classical

variable {X D : Type} [Fintype D] {S : X → Data D}
  {K : X → Type} [∀ x,Field (K x)] {d a l u : ℕ}
  (P : ∀ q : HeadRequest S,Fin d → Matrix D D (K q.1))
  (lineCount : ∀ x,(S x).C → Fin a → Fin d → ℕ)
  (x : X) (k : (S x).C × Fin a)

variable (small : ∀ i : BlockLetter P x k,
    lineCount x k.1 k.2 (TerminalAlphabet.select P ⟨x,k.1⟩ i) ≤ l)

def nameCode (z : LineName P lineCount x k) : Fin (keys (l := l) P lineCount x k).length :=
  Classical.choose (select_some P lineCount x k (TerminalAlphabet.select P ⟨x,k.1⟩ z.1)
    (Fin.castLE (small z.1) z.2) (TerminalAlphabet.select_live P _ _) z.2.isLt)

theorem nameCode_select (z : LineName P lineCount x k) :
    select P lineCount x k (nameCode P lineCount x k small z) =
      some (TerminalAlphabet.select P ⟨x,k.1⟩ z.1,Fin.castLE (small z.1) z.2) :=
  Classical.choose_spec (select_some P lineCount x k (TerminalAlphabet.select P ⟨x,k.1⟩ z.1)
    (Fin.castLE (small z.1) z.2) (TerminalAlphabet.select_live P _ _) z.2.isLt)

theorem nameCode_injective : Function.Injective (nameCode P lineCount x k small) := by
  rintro ⟨i,s⟩ ⟨j,t⟩ eq
  have h := congrArg (select (l := l) P lineCount x k) eq
  rw [nameCode_select,nameCode_select] at h
  have pair := Option.some.inj h
  have ij : i = j := (TerminalAlphabet.select P ⟨x,k.1⟩).injective (congrArg Prod.fst pair)
  subst j
  have st : s = t := Fin.ext (congrArg (fun v : Fin d × Fin l => v.2.val) pair)
  subst t
  rfl

variable (existsName : Nonempty (LineName P lineCount x k))

include existsName small in
theorem select_defined (word : Fin (keys (l := l) P lineCount x k).length) :
    ∃ i j,select P lineCount x k word = some (i,j) := by
  obtain ⟨z⟩ := existsName
  have hasLine := nameCode_select P lineCount x k small z
  cases hw : (keys (l := l) P lineCount x k).get word with
  | some p =>
    exact ⟨(finProdFinEquiv.symm p).1,(finProdFinEquiv.symm p).2,
      by rw [select,hw,Option.map_some]⟩
  | none =>
    have belongs := List.get_mem (keys (l := l) P lineCount x k) word
    rw [hw] at belongs
    have empty := (mem_keys_none P lineCount x k).mp belongs
    have code := List.get_mem (keys (l := l) P lineCount x k)
      (nameCode P lineCount x k small z)
    cases h : (keys (l := l) P lineCount x k).get (nameCode P lineCount x k small z) with
    | none =>
      rw [select,h,Option.map_none] at hasLine
      contradiction
    | some p =>
      rw [h] at code
      simp [keys,empty] at code

include existsName in
theorem nameCode_surjective : Function.Surjective (nameCode P lineCount x k small) := by
  intro word
  obtain ⟨i,j,h⟩ := select_defined P lineCount x k small existsName word
  obtain ⟨live,size⟩ := selected_live P lineCount x k word h
  obtain ⟨a,rfl⟩ := List.mem_iff_get.mp ((TerminalAlphabet.mem_labels P ⟨x,k.1⟩ i).mpr live)
  let z : LineName P lineCount x k := ⟨a,⟨j.val,size⟩⟩
  refine ⟨z,select_injective P lineCount x k ?_⟩
  rw [nameCode_select,h]
  rfl

def lineUnion : Fin (keys (l := l) P lineCount x k).length ≃ LineName P lineCount x k :=
  (Equiv.ofBijective (nameCode P lineCount x k small)
    ⟨nameCode_injective P lineCount x k small,
     nameCode_surjective P lineCount x k small existsName⟩).symm

theorem lineUnion_select (word : Fin (keys (l := l) P lineCount x k).length) :
    let z := lineUnion P lineCount x k small existsName word
    select P lineCount x k word = some
      (TerminalAlphabet.select P ⟨x,k.1⟩ z.1,Fin.castLE (small z.1) z.2) := by
  let e := lineUnion P lineCount x k small existsName
  have h := nameCode_select P lineCount x k small (e word)
  have same : nameCode P lineCount x k small (e word) = word := e.symm_apply_apply word
  rw [same] at h
  exact h

variable (bound : d ≤ u) (q : TerminalAlphabet.Queries P bound)
  (p : (S q.1).C × Fin a)
  (short : ∀ i : BlockLetter P q.1 p,
    lineCount q.1 p.1 p.2 (TerminalAlphabet.select P ⟨q.1,p.1⟩ i) ≤ l)
  (live : Nonempty (LineName P lineCount q.1 p))

theorem sameSector_union (word : Fin (keys (l := l) P lineCount q.1 p).length) :
    SameSector P lineCount bound q p word ↔
      (lineUnion P lineCount q.1 p short live word).1 = q.2 p.1 := by
  unfold SameSector
  rw [lineUnion_select P lineCount q.1 p short live word]
  constructor
  · rintro ⟨j,eq⟩
    exact (TerminalAlphabet.select P ⟨q.1,p.1⟩).injective (congrArg Prod.fst (Option.some.inj eq))
  · intro h
    refine ⟨_,congrArg some (Prod.ext ?_ rfl)⟩
    exact congrArg (TerminalAlphabet.select P ⟨q.1,p.1⟩) h

theorem lineUnion_packet
    (z : Fin (lineCount q.1 p.1 p.2 (TerminalAlphabet.chosen P bound q p.1))) :
    lineUnion P lineCount q.1 p short live
      (selectedPacketCode P lineCount bound q p (short (q.2 p.1)) z) = ⟨q.2 p.1,z⟩ := by
  let e := lineUnion P lineCount q.1 p short live
  apply e.symm.injective
  rw [Equiv.symm_apply_apply]
  apply select_injective P lineCount q.1 p
  exact (packetCodes_select P lineCount bound q p (short (q.2 p.1)) z).trans
    (nameCode_select P lineCount q.1 p short ⟨q.2 p.1,z⟩).symm

end Holant.Channel.Filtration.Data.TerminalLineAlphabet
