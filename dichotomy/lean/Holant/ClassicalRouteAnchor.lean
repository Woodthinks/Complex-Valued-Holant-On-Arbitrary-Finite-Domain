import Holant.ClassicalRouteMenus
import Holant.ClassicalLiftGate
import Holant.ClassicalLiftBlock

/-! The start of a route is the identity on its selected matrix
sector. Vectorizing the controlled projection realizes its transfer
on a pair of opposing placements. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Holant.Pauli.Route
open Matrix Channel Cook.Directed ClassicalSum.Cycle Display Conditional Transition
open scoped Classical ComplexOrder Kronecker

variable {α D X A I : Type} [Fintype α] [DecidableEq α] [Fintype D] [DecidableEq D]
  [Nonempty D] [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
  [Fintype I] [DecidableEq I] {G : Bundle α} {S : Set (Gate G D)}
  {U : Placement α D X} {P : Placement α D A} {E : I → Op A} {F : I → Op X}

omit [DecidableEq I] in
theorem available_Y (H : Physical S) (h : Code S P E)
    (hp : ∀ i,(F i)ᴴ = F i) (hg : (P.pair U).Allows S (Register.control E F)) :
    Available S P E U.dual U (fun i => Y (F i)) := by
  have hgate := ((same P).parallel (swap U.dual U)).move (vectorize H h hg)
  refine Eq.mp (congrArg ((P.pair (U.dual.pair U)).Allows S) ?_) hgate
  ext ⟨a,x,y⟩ ⟨b,z,w⟩
  simp only [Register.control,Matrix.submatrix_apply,Equiv.prodCongr_apply,Equiv.refl_apply,
    Prod.map_apply,Equiv.prodComm_apply,Prod.swap_prod_mk,
    Matrix.sum_apply,Matrix.kronecker_apply,vecMulVec_apply,Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => congrArg (E i a b * ·) ?_
  have he : star (F i w z) = F i z w := congrFun (congrFun (hp i) z) w
  change F i y x * star (F i w z) = F i y x * F i z w
  rw [he]

variable {J : Type} {Q : J → Op X} (name : I → J)

def anchorRows (H : Physical S) (h : Code S P E) (hq : ∀ i,Support (Q (name i)))
    (hp : ∀ i,(Q (name i))ᴴ = Q (name i))
    (hg : (P.pair U).Allows S (Register.control E (Q ∘ name))) :
    OpenRows S U U Q Q where
  labels := I
  space := A
  control := P
  sectors := E
  code := h
  maps i := Y (Q (name i))
  physical := available_Y H h hp hg
  a := name
  b := name
  transfer i _ :=
    let q := hq i
    ⟨Q (name i),True,q,q,fun _ => ⟨Q (name i),⟨q.square,q.square,q.square,q.square⟩,rfl⟩,
      fun h => (h trivial).elim⟩

end Holant.Pauli.Route

namespace Holant.Pauli.Slot.Grid
open Matrix Channel Cook.Directed Display Conditional Hilbert
open scoped Classical ComplexOrder Kronecker

variable {α D X I : Type} [Fintype α] [DecidableEq α] [Fintype D] [DecidableEq D]
  [Nonempty D] [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
  {G : Bundle α} {S : Set (Gate G D)} {U : Placement α D X} {E : I → Op X}
  (L : Grid E)

omit [DecidableEq I] in
theorem matrixSector_control (H : Physical S) (h : Code S U E) (i : L.I)
    (hg : (U.pair U).Allows S (L.gate {i})) :
    (U.pair (Physical.matrices U)).Allows S (Register.control E (L.matrixSector i)) := by
  have hc := (fiber H h.sectors h.copy h.copy).mul (Route.independent H h hg)
  rw [h.sectors.mul] at hc
  have hs := turn_gate H h hc
  let c (j : I) := (Fintype.card (rest (L.T j) i) : ℂ)
  have hturn (j : I) : turn ((E j ⊗ₖ E j) * L.gate {i}) = c j • L.matrixSector i j := by
    rw [← L.position_range i j,L.on_label i h.sectors j,localSwap,turn_space]
  simp only [hturn] at hs
  let R (j : I) := E j ⊗ₖ L.matrixSector i j
  have hR : Sectors R := by
    let g := prod_sectors h.sectors (L.matrix_sectors i h.sectors)
    exact ⟨fun j => g.adj (j,j),fun j => g.idem (j,j),fun j k hn => g.orth (j,j) (k,k)
      (fun he => hn (congrArg Prod.fst he)),fun j => g.live (j,j)⟩
  have hdiag : (U.pair (Physical.matrices U)).Allows S (diag R c) := by
    simpa only [Register.control,Display.diag,R,Matrix.kronecker_smul] using hs
  have hpos (j : I) : 0 < c j := Nat.cast_pos.mpr Fintype.card_pos
  change (U.pair (Physical.matrices U)).Allows S (∑ j,R j)
  rw [← Display.diag_one,← diag_zero hR hpos]
  exact H.supported_power _ hdiag _

end Holant.Pauli.Slot.Grid
