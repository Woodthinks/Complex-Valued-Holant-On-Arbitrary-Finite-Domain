import Holant.ScalarCoverNativeData
import Holant.KernelExact
import Holant.SharedTheorem
import Holant.ScalarCoverLabelledSum

set_option autoImplicit false
set_option maxHeartbeats 520000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Matrix Channel Cook.Directed Change Slot.Array Many.Local
open Channel.Filtration.Physical (Input)
open Holant.Pauli.Torus PhaseFlow.Palette Oracle.Chart Oracle.Tour
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D] [DecidableEq D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection}
  {A : W.Diagonal r} {F : W.Slots} {pin : (Σ v, I v) ≃ C × Bool}
  {P : Plan pin A F} (B : P.Viewed) (hal : Aligned N.sides pin)
  {f : Input ℂ D I} {k : Type} [Field k] (ν : Descent.Place k)
  {L : Set ℂ} (table : ∀ v, Book F f L v) (edge : C → Equiv.Perm Unit)
  (y : Input k D I)

variable {occupation : Unit → ∀ v, Occupied W f v}
  {blocks : ∀ u,CoverBlock (A:=A) (F:=F) occupation u}
  (entries : IntegralRows ν table occupation blocks)
  (matrices : ∀ p : CoverPair occupation blocks, ResiduePair (K:=k) occupation blocks p)
  (weight : Unit × V → kˣ)

/- Evaluate the whole sector from its row identities. The matrix and
register factors use exactly the same coordinates as the solver fibre. -/
set_option maxHeartbeats 3000000 in
shared_theorem sector_values_of_product
    (compatible : ∀ u e,(B.branchNetwork f).label e true
      (occupation (edge e u) ((B.branchNetwork f).site e true)) =
        (B.branchNetwork f).label e false (occupation u ((B.branchNetwork f).site e false)))
    (localRows : ∀ (u : Unit × V) (z : Config (W.Row u.2 (occupation u.1 u.2).val)),
      y u.2 (B.word u.2 (occupation u.1 u.2).val z) = (weight u : k) *
        (ν.reduce (entries.val.reg u (fun i => z i.val)) *
          ∏ j : (blocks u).ready.LeftOut (retained occupation u),
            matrices ⟨u,j⟩ (z j.val.val.1) (z j.val.val.2))) :=
  show sectorLocalValue B ν table y entries matrices weight ∧
      sectorExactValue B hal ν table edge y entries matrices weight
        (fun e => B.coverSector occupation ((),e)) compatible from by
    refine ⟨?_,?_⟩
    · kernel_exact localRows
    unfold sectorExactValue
    intro Γ _ Q
    kernel_exact B.labelledSum_solverFibre edge occupation compatible hal blocks Q
      (fun u r => ν.reduce (entries.val.reg u r)) matrices y (fun u => (weight u : k))
      (fun b u => localRows u (B.axisRows edge occupation compatible b u))

end Holant.Pauli.Sites.Selection.Plan.Viewed
