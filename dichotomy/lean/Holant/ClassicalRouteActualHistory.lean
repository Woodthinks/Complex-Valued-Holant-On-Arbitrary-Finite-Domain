import Holant.ClassicalRouteActualNumbered

/-! The bounded numerical route uses the same ordered physical visits
in every prefix. Its complex schedule is built from those visits and
the initial physical anchor. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace Holant.Pauli.Sites.Selection

open Matrix Channel Cook.Directed Oracle.Transfer Route
open scoped Classical

variable {α D V X : Type} [Fintype α] [DecidableEq α] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle α} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {W : N.Selection}
  {f : ∀ v, Change.Config (Local I (fun _ => D) v) → ℂ}
  {he : ∀ p,N.e p = Equiv.refl D} {b d n : ℕ}

structure NumberedVisit (W : N.Selection) (he : ∀ p,N.e p = Equiv.refl D) (s t : W.Formal) where
  vertex : V
  enter : W.Positions vertex
  exit : W.Positions vertex
  different : enter ≠ exit
  source : (⟨⟨vertex,enter.1⟩,enter.2⟩ : W.Formal) = s
  target : W.oppositeFormal he ⟨⟨vertex,exit.1⟩,exit.2⟩ = t

namespace NumberedVisit

variable {s t : W.Formal} (visit : NumberedVisit W he s t)

def rows (H : Pauli.Physical S) (hf : W.Flat f) :
    OpenRows S (W.routePlacement s) (W.routePlacement t) (W.routeProjections s) (W.routeProjections t) := by
  rcases visit with ⟨v,i,j,hij,hs,ht⟩
  subst s
  subst t
  exact W.routeVisit H hf he v i j hij

theorem rows_actual (H : Pauli.Physical S) (hf : W.Flat f) {z : PhysicalKey D}
    (h : z ∈ (visit.rows H hf).keys) : W.NumberedRow f s t z := by
  rcases visit with ⟨v,i,j,hij,hs,ht⟩
  subst s
  subst t
  exact W.routeVisit_actual H hf he v i j hij h

end NumberedVisit

structure NumberedHistory (W : N.Selection) (he : ∀ p,N.e p = Equiv.refl D) (n : ℕ) where
  site : Fin (n+2) → W.Formal
  visit : ∀ i : Fin (n+1), NumberedVisit W he (site i.castSucc) (site i.succ)

namespace NumberedHistory

variable (path : NumberedHistory W he n) (H : Pauli.Physical S) (hf : W.Flat f)

abbrev anchor := W.routeAnchor H (path.site 0)
abbrev step (i : Fin (n+1)) := (path.visit i).rows H hf

variable (enter : X → (path.anchor H).labels) (visit : ∀ i, X → (path.step H hf i).labels)

def schedule : Oracle.Transfer.Visits X (Fintype.card D) (Fintype.card (D × D)) ℂ n where
  initial := (path.anchor H).keys
  options i := (path.step H hf i).keys
  enter := (path.anchor H).key ∘ enter
  action i := (path.step H hf i).key ∘ visit i

def lists : Lists S (path.schedule H hf enter visit).schedule :=
  listsOfRows (site := W.routePlacement ∘ path.site) (E := W.routeProjections ∘ path.site)
    (path.anchor H) (path.step H hf) enter visit

def menus (orth : ∀ i a b, a ≠ b → W.routeProjections (path.site i) a * W.routeProjections (path.site i) b = 0) :
    Menus (path.lists H hf enter visit) :=
  menusOfRows (site := W.routePlacement ∘ path.site) (E := W.routeProjections ∘ path.site)
    (path.anchor H) (path.step H hf) enter visit orth

def physicalMenus : Menus (path.lists H hf enter visit) :=
  path.menus H hf enter visit (fun i a b => Route.padSectors_orth (W.edgeSectors_sectors (path.site i))
    (W.blockNumbers (path.site i).1) (matrixAlphabet D) a b)

theorem reaches_actual {i : Fin ((path.schedule H hf enter visit).schedule.steps+1)} {a : PhysicalKey D}
    (h : (path.schedule H hf enter visit).schedule.Reaches i a) : W.NumberedRow f (path.site 0) (path.site i) a := by
  induction h with
  | start key => exact W.routeAnchor_actual H _ key
  | @next i a b _ branch equal ih =>
    exact NumberedRow.comp W hf ih ((path.visit i).rows_actual H hf branch) equal

theorem closed_row (closed : path.site (Fin.last _) = path.site 0) {a : PhysicalKey D}
    (h : (path.schedule H hf enter visit).schedule.Reaches (Fin.last _) a) (same : a.1 = a.2.1) :
    ∃ (j : (W.item (path.site 0).1).J), W.blockNumbers (path.site 0).1 j = a.1 ∧
      W.ActualRow f (pointAt (path.site 0) j) (pointAt (path.site 0) j)
        (unnumberTransfer (matrixAlphabet D) a.2.2) := by
  have row := path.reaches_actual H hf enter visit h
  change W.NumberedRow f (path.site 0) (path.site (Fin.last _)) a at row
  rw [closed] at row
  exact NumberedRow.closed W row same

omit [DecidableEq D] in
theorem fit_start : Placement.Order (Physical.matrices (N.position (path.site 0).1))
    (W.routePlacement (path.site 0)) (matrixAlphabet D).symm :=
  (Route.order (W.edgePlacement (path.site 0)) (matrixAlphabet D)).inverse

end NumberedHistory
end Holant.Pauli.Sites.Selection
