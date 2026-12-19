import Holant.ClassicalRouteAnchor
import Holant.ClassicalRouteNumbered
import Holant.ClassicalRouteCut

/-! An anchor and each physical visit use the matrix placement of the
same formal incidence. Consecutive visits share one numbering of its
block projections. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace Holant.Pauli.Sites.Selection
open Matrix Channel Cook.Directed Conditional Display Route Slot.Hilbert
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)} [Fintype V] [DecidableEq V]
  {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} (W : N.Selection)
  {f : ∀ v,Change.Config (Local I (fun _ => D) v) → ℂ}

def anchorFormal (H : Pauli.Physical S) (s : W.Formal) :
    OpenRows S (W.edgePlacement s) (W.edgePlacement s) (W.edgeSectors s) (W.edgeSectors s) :=
  let T := W.item s.1
  let h : Code S (N.position s.1) T.E := ⟨T.panel.sectors,T.panel.gate⟩
  anchorRows id H h (fun j => legal (T.L.position_iso s.2 j))
    (fun j => (T.L.matrix_sectors s.2 T.panel.sectors).adj j)
    (T.L.matrixSector_control H h s.2 (T.gates {s.2}))

abbrev MatrixIndex (D : Type) [Fintype D] := Fin (Fintype.card (D × D))

def matrixAlphabet (D : Type) [Fintype D] : MatrixIndex D ≃ D × D := (Fintype.equivFin _).symm

def blockNumbers (u : Σ v,I v) : (W.item u).J ↪ Fin (Fintype.card D) :=
  (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (W.item u).size)

abbrev routePlacement (s : W.Formal) := Route.placement (W.edgePlacement s) (matrixAlphabet D)
abbrev routeProjections (s : W.Formal) :=
  Route.padSectors (W.edgeSectors s) (W.blockNumbers s.1) (matrixAlphabet D)

def routeAnchor (H : Pauli.Physical S) (s : W.Formal) :
    OpenRows S (W.routePlacement s) (W.routePlacement s) (W.routeProjections s) (W.routeProjections s) :=
  (W.anchorFormal H s).numbered (matrixAlphabet D) (W.blockNumbers s.1) (W.blockNumbers s.1)

def routeVisit (H : Pauli.Physical S) (hf : W.Flat f)
    (he : ∀ u,N.e u = Equiv.refl D) (v : V) (i j : W.Positions v) (hn : i ≠ j) :
    let s : W.Formal := ⟨⟨v,i.1⟩,i.2⟩
    let t := W.oppositeFormal he ⟨⟨v,j.1⟩,j.2⟩
    OpenRows S (W.routePlacement s) (W.routePlacement t) (W.routeProjections s) (W.routeProjections t) :=
  (W.visitRows H hf he v i j hn).numbered (matrixAlphabet D)
    (W.blockNumbers ⟨v,i.1⟩) (W.blockNumbers (N.σ ⟨v,j.1⟩))

omit [DecidableEq V] in
theorem routeAnchor_key (H : Pauli.Physical S) (s : W.Formal) (j : (W.item s.1).J) :
    (W.routeAnchor H s).key j = some (W.blockNumbers s.1 j,W.blockNumbers s.1 j,
      ClassicalSum.Cycle.Transition.Y (W.routeProjections s (W.blockNumbers s.1 j))) := by
  have hp := legal ((W.item s.1).L.position_iso s.2 j)
  let e := matrixAlphabet D
  let Q := (W.edgeSectors s j).submatrix e e
  have hQ : ClassicalSum.Cycle.Transition.Support Q := by
    refine ⟨?_,?_⟩
    · change (W.edgeSectors s j).submatrix e e * (W.edgeSectors s j).submatrix e e =
        (W.edgeSectors s j).submatrix e e
      have h := hp.square
      change W.edgeSectors s j * W.edgeSectors s j = W.edgeSectors s j at h
      rw [Matrix.submatrix_mul_equiv (W.edgeSectors s j) (W.edgeSectors s j) e e e,h]
    · exact fun h => hp.unit ((e.sum_comp (fun k => W.edgeSectors s j k k)).symm.trans h)
  have hstep : ClassicalSum.Cycle.Transition.Step Q Q Q (ClassicalSum.Cycle.Transition.Y Q) True :=
    ⟨hQ,hQ,fun _ => ⟨Q,⟨hQ.square,hQ.square,hQ.square,hQ.square⟩,rfl⟩,
      fun h => (h trivial).elim⟩
  let k := W.blockNumbers s.1 j
  change (if ClassicalSum.Cycle.Transition.Y Q = 0 then none else
    some (k,k,ClassicalSum.Cycle.Transition.Y Q)) =
      some (k,k,ClassicalSum.Cycle.Transition.Y
        (Route.padSectors (W.edgeSectors s) (W.blockNumbers s.1) e (W.blockNumbers s.1 j)))
  rw [ite_eq_right (map_live hstep),Route.padSectors_name]

end Holant.Pauli.Sites.Selection
