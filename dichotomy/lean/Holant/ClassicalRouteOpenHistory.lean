import Holant.ClassicalRouteNamedHistory
import Holant.ClassicalRouteActualTerminal

/-! A physical history of an open route is completed by the final
anchor, which is after all original prefix catalogs. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace Holant.Pauli.Sites.Selection
open Matrix Channel Cook.Directed ClassicalSum.Cycle Oracle.Transfer Route
open scoped Classical

variable {α D V : Type} [Fintype α] [DecidableEq α] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle α} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {W : N.Selection}
  {f : ∀ v,Change.Config (Local I (fun _ => D) v) → ℂ}
  {he : ∀ p,N.e p = Equiv.refl D} {b n : ℕ}

structure OpenNumberedHistory (W : N.Selection) (he : ∀ p,N.e p = Equiv.refl D) (n : ℕ) where
  site : Fin (n+1) → W.Formal
  visit : ∀ i : Fin n,NumberedVisit W he (site i.castSucc) (site i.succ)

namespace OpenNumberedHistory
variable (path : OpenNumberedHistory W he n) (name : BlockNames W b)
  (H : Pauli.Physical S) (hf : W.Flat f)

def completedSite : Fin (n+2) → W.Formal := Fin.snoc path.site (path.site (Fin.last n))

omit [DecidableEq D] in
theorem completedSite_cast (i : Fin (n+1)) : path.completedSite i.castSucc = path.site i := by
  simp [completedSite]

omit [DecidableEq D] in
theorem completedSite_last : path.completedSite (Fin.last (n+1)) = path.site (Fin.last n) := by
  simp [completedSite]

def firstRows : OpenRows S (W.routePlacement (path.completedSite 0)) (W.routePlacement (path.completedSite 0))
    (namedProjections name (path.completedSite 0)) (namedProjections name (path.completedSite 0)) :=
  namedAnchor name H (path.completedSite 0)

private def moveRows {a b' c e : W.Formal} (src : a = c) (dst : b' = e)
    (rows : OpenRows S (W.routePlacement a) (W.routePlacement b')
      (namedProjections name a) (namedProjections name b')) :
    OpenRows S (W.routePlacement c) (W.routePlacement e)
      (namedProjections name c) (namedProjections name e) := by
  subst c e
  exact rows

omit [DecidableEq D] in
private theorem moveRows_keys {a b' c e : W.Formal} (src : a = c) (dst : b' = e)
    (rows : OpenRows S (W.routePlacement a) (W.routePlacement b')
      (namedProjections name a) (namedProjections name b')) :
    (moveRows name src dst rows).keys = rows.keys := by
  subst c e
  rfl

def stepRows (i : Fin (n+1)) :
    OpenRows S (W.routePlacement (path.completedSite i.castSucc)) (W.routePlacement (path.completedSite i.succ))
      (namedProjections name (path.completedSite i.castSucc)) (namedProjections name (path.completedSite i.succ)) := by
  by_cases h : i.val < n
  · let k : Fin n := ⟨i.val,h⟩
    exact moveRows name (path.completedSite_cast i).symm
      (path.completedSite_cast k.succ).symm ((path.visit k).named name H hf)
  · have eq : i = Fin.last n := Fin.ext (by change i.val = n; omega)
    have src : path.site (Fin.last n) = path.completedSite i.castSucc := by
      rw [eq,path.completedSite_cast]
    have dst : path.site (Fin.last n) = path.completedSite i.succ := by
      rw [eq]
      exact path.completedSite_last.symm
    exact moveRows name src dst (namedAnchor name H (path.site (Fin.last n)))

def schedule : Oracle.Transfer.Visits Empty b (Fintype.card (D × D)) ℂ n where
  initial := (path.firstRows name H).keys
  options i := (path.stepRows name H hf i).keys
  enter x := nomatch x
  action _ x := nomatch x

def lists : Lists S (path.schedule name H hf).schedule where
  site := W.routePlacement ∘ path.completedSite
  E := namedProjections name ∘ path.completedSite
  initial _ := (path.firstRows name H).keys_step
  entry i _ := (path.stepRows name H hf i).keys_step
  pairInitial _ h _ := (path.firstRows name H).keys_both h
  pairEntry i _ h _ := (path.stepRows name H hf i).keys_both h

theorem stepRows_real (i : Fin n) :
    (path.stepRows name H hf i.castSucc).keys = ((path.visit i).named name H hf).keys := by
  unfold stepRows
  rw [dite_eq_left (show i.castSucc.val < n from i.isLt),moveRows_keys]
  rfl

theorem stepRows_last :
    (path.stepRows name H hf (Fin.last n)).keys = (namedAnchor name H (path.site (Fin.last n))).keys := by
  unfold stepRows
  rw [dite_eq_right (show ¬ (Fin.last n).val < n from (lt_irrefl n)),moveRows_keys]

variable {K L Y : Type} [Field K] [Field L]
  {B : Oracle.Transfer.Visits Y b (Fintype.card (D × D)) K n}

structure ArithmeticRows (B : Oracle.Transfer.Visits Y b (Fintype.card (D × D)) K n) where
  sector : W.Formal → Fin b → Matrix (Fin (Fintype.card (D × D))) (Fin (Fintype.card (D × D))) K
  initial : ∀ a ∈ B.initial, StepAt (sector (path.completedSite 0) a.1)
    (sector (path.completedSite 0) a.2.1) a.2.2
  entry : ∀ i a, a ∈ B.options i →
    StepAt (sector (path.completedSite i.castSucc) a.1) (sector (path.completedSite i.succ) a.2.1) a.2.2

/-- The passage works for a short history without requiring its last
physical endpoint to return to the initial vertex. -/
def spinPassage (rows : path.ArithmeticRows B) (frame : W.Formal → SpinFrame D L) :
    SpinPassage S D L (path.schedule name H hf) B where
  cert := path.lists name H hf
  model := ⟨rows.sector ∘ path.completedSite,rows.initial,rows.entry⟩
  hermitian i := Route.padSectors_hermitian (W.edgeSectors_sectors (path.completedSite 0))
    (name (path.completedSite 0)) (matrixAlphabet D) i
  frame := frame ∘ path.completedSite
end OpenNumberedHistory
end Holant.Pauli.Sites.Selection
