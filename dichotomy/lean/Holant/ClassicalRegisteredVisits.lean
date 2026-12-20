import Holant.ClassicalRouteNamedTerminal
import Holant.ClassicalRoutePhysicalReads
import Holant.ClassicalRouteNamedVisitKey

/-! A single incidence assignment feeds the initial label and every
visit of a named route, including repeated visits to the same vertex. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Sites.Selection
open Matrix Channel Cook.Directed ClassicalSum Display Change
open scoped Classical
attribute [local instance] tupleSort Family.tupleEq

variable {C D V σ J : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  [Nonempty D] {G : Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {W : N.Selection} {he : ∀ p,N.e p = Equiv.refl D}
  {f : ∀ v,Config (Local I (fun _ => D) v) → ℂ}
  {b n : ℕ} (name : BlockNames W b) (H : Physical S) (hf : W.Flat f)

abbrev IncidenceLabels (W : N.Selection) := ∀ p,W.J p

def NumberedVisit.localLabel {s t : W.Formal} (v : NumberedVisit W he s t)
    (a : W.IncidenceLabels) : (v.named name H hf).labels := by
  rcases v with ⟨u,i,j,hij,hs,ht⟩
  subst s
  subst t
  exact fun k => a ⟨u,k⟩

namespace NumberedHistory

variable (path : NumberedHistory W he n)

def startLabel (a : W.IncidenceLabels) : (path.namedStart name H).labels :=
  a (path.site 0).1

def stepLabel (i : Fin (n+1)) (a : W.IncidenceLabels) : (path.namedStep name H hf i).labels :=
  (path.visit i).localLabel name H hf a

abbrev visitsOnLabels := path.namedSchedule name H hf
  (path.startLabel name H) (path.stepLabel name H hf)

theorem visitsOnLabels_available (a : W.IncidenceLabels) :
    (path.visitsOnLabels name H hf).schedule.available a := by
  constructor
  · intro z h
    exact ((path.namedStart name H).mem_keys z).mpr ⟨path.startLabel name H a,h⟩
  intro i z h
  exact ((path.namedStep name H hf i).mem_keys z).mpr ⟨path.stepLabel name H hf i a,h⟩

end NumberedHistory

variable {L : σ → Type} [∀ u,Fintype (L u)] [Fintype J] [DecidableEq J]
  (K : Display.Catalog S L) (s : J → σ) (choose : Tuple L s → W.IncidenceLabels)
  (read : ∀ p,Display.Reads S (K.place s) (K.sectors s) (N.position p) (W.item p).E
    (fun y => choose y p))

include read in
theorem NumberedVisit.localLabel_read {a b' : W.Formal} (visit : NumberedVisit W he a b') :
    let rows := visit.named name H hf
    Display.Reads S (K.place s) (K.sectors s) rows.control rows.sectors
      (fun y => visit.localLabel name H hf (choose y)) := by
  rcases visit with ⟨v,i,j,different,source,target⟩
  subst a
  subst b'
  exact Display.Reads.tuple H (K.joint H s) W.catalog (fun k => ⟨v,k⟩) _
    (fun k => read ⟨v,k⟩)

namespace NumberedHistory
variable (path : NumberedHistory W he n)

include read in
theorem startLabel_read :
    let rows := path.namedStart name H
    Display.Reads S (K.place s) (K.sectors s) rows.control rows.sectors
      (fun y => path.startLabel name H (choose y)) :=
  read (path.site 0).1

include read in
theorem stepLabel_read (i : Fin (n+1)) :
    let rows := path.namedStep name H hf i
    Display.Reads S (K.place s) (K.sectors s) rows.control rows.sectors
      (fun y => path.stepLabel name H hf i (choose y)) :=
  (path.visit i).localLabel_read name H hf K s choose read

end NumberedHistory

end Holant.Pauli.Sites.Selection
