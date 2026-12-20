import Holant.ClassicalRegisteredVisits
import Holant.ClassicalRouteNamedTerminal
import Holant.ClassicalRouteOptionLocal

/-! For closed histories the coefficient book need only cover the
present options in each direction, allowing arbitrarily many unused
sector labels. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
noncomputable section

namespace Holant.Pauli.Sites.Selection.NumberedHistory
open Matrix Channel Cook.Directed ClassicalSum.Cycle Oracle.Transfer Oracle.Chart.Transfer Route
open scoped Classical

variable {α D V K L Y : Type} [Fintype α] [DecidableEq α] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle α} {S : Set (Gate G D)} [Fintype V] [Field K] [Field L]
  {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {W : N.Selection}
  {f : ∀ v,Change.Config (Local I (fun _ => D) v) → ℂ}
  {he : ∀ p,N.e p = Equiv.refl D} {n : ℕ}
  (path : NumberedHistory W he n) (name : BlockNames W (Fintype.card D))
  (H : Pauli.Physical S) (hf : W.Flat f)
  {B : Oracle.Transfer.Visits Y (Fintype.card D) (Fintype.card (D × D)) K n}
  (rows : path.ArithmeticRows B) (frame : W.Formal → SpinFrame D L)
  (ν : Descent.Place L) (ι : K →+* L)

local notation "P" => (path.namedSpinPassage name H hf (path.startLabel name H) (path.stepLabel name H hf) rows frame)
local notation "L₀" => (SpinPassage.passage P (matrixAlphabet D) ν.A.subtype ν.reduce ι Subtype.val_injective)

/-- Dead sector labels have no output and therefore require no physical
label; every present key is covered in both directions. -/
theorem named_local_of_present_visits {J₀ : Type} {J : Fin (n+1) → Type}
    (numericalStart : List J₀) (numericalVisit : ∀ i,List (J i))
    (start : J₀ → Option (Key (Fintype.card D) (Fintype.card (D × D)) K))
    (visit : ∀ i,J i → Option (Key (Fintype.card D) (Fintype.card (D × D)) K))
    (startList : B.initial = numericalStart.filterMap start)
    (visitList : ∀ i,B.options i = (numericalVisit i).filterMap (visit i))
    (startToPhysical : ∀ a ∈ numericalStart,∀ v,start a = some v →
      ∃ b : (path.namedStart name H).labels,Option.Rel (L₀).initial ((path.namedStart name H).key b) (some v))
    (startToNumerical : ∀ a : (path.namedStart name H).labels,∀ u,(path.namedStart name H).key a = some u →
      ∃ b ∈ numericalStart,Option.Rel (L₀).initial (some u) (start b))
    (visitToPhysical : ∀ i a, a ∈ numericalVisit i → ∀ v,visit i a = some v →
      ∃ b : (path.namedStep name H hf i).labels,
        Option.Rel ((L₀).localRel i) ((path.namedStep name H hf i).key b) (some v))
    (visitToNumerical : ∀ i (a : (path.namedStep name H hf i).labels),∀ u,
      (path.namedStep name H hf i).key a = some u → ∃ b ∈ numericalVisit i,
        Option.Rel ((L₀).localRel i) (some u) (visit i b)) : (L₀).Local := by
  apply Passage.local_of_present_option_covers L₀
    (Finset.univ.toList) numericalStart (fun i => Finset.univ.toList) numericalVisit
    (path.namedStart name H).key start (fun i => (path.namedStep name H hf i).key) visit
  · rfl
  · exact startList
  · intro i
    rfl
  · exact visitList
  · intro a ha v hv
    obtain ⟨b,h⟩ := startToPhysical a ha v hv
    exact ⟨b,by simp,h⟩
  · intro a ha u hu
    exact startToNumerical a u hu
  · intro i a ha v hv
    obtain ⟨b,h⟩ := visitToPhysical i a ha v hv
    exact ⟨b,by simp,h⟩
  · intro i a ha u hu
    exact visitToNumerical i a u hu

end Holant.Pauli.Sites.Selection.NumberedHistory
