import Holant.ClassicalRouteOpenHistory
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

omit [DecidableEq D] in
/-- Assemble an open physical history from independent local visits.
Injective endpoint coding makes adjacent selected visits agree. -/
theorem openNumberedHistory_of_steps {B : Type} (code : W.Formal → B)
    (injective : Function.Injective code) (position : Fin (n+1) → B)
    (first : W.Formal) (firstCode : code first = position 0)
    (step : ∀ k : Fin n, ∃ s t : W.Formal,Nonempty (NumberedVisit W he s t) ∧
      code s = position k.castSucc ∧ code t = position k.succ) :
    ∃ history : OpenNumberedHistory W he n,∀ k,code (history.site k) = position k := by
  cases n with
  | zero =>
    let history : OpenNumberedHistory W he 0 := ⟨fun _ => first,fun k => Fin.elim0 k⟩
    refine ⟨history,?_⟩
    intro k
    have eq : k = 0 := Fin.ext (show k.val = 0 by omega)
    simpa [history,eq] using firstCode
  | succ m =>
    choose source target visits sourceCode targetCode using step
    let finish : Fin (m+1) := Fin.last m
    let sites : Fin (m+2) → W.Formal := Fin.snoc source (target finish)
    have siteCode (k : Fin (m+2)) : code (sites k) = position k := by
      by_cases h : k.val < m+1
      · let j : Fin (m+1) := ⟨k.val,h⟩
        have eq : k = j.castSucc := Fin.ext rfl
        rw [eq]
        simpa [sites] using sourceCode j
      · have eq : k = Fin.last (m+1) := Fin.ext (show k.val = m+1 by omega)
        subst k
        simpa [sites,finish] using targetCode finish
    let history : OpenNumberedHistory W he (m+1) :=
      ⟨sites,fun k => by
        have firstEq : sites k.castSucc = source k := injective (by
          rw [siteCode,sourceCode])
        have secondEq : sites k.succ = target k := injective (by
          rw [siteCode,targetCode])
        simpa only [firstEq,secondEq] using Classical.choice (visits k)⟩
    exact ⟨history,siteCode⟩

/-- An open history with one extra visit is a numbered closed-size
history; closure is recorded by the endpoint coding separately. -/
def OpenNumberedHistory.toNumberedHistory (history : OpenNumberedHistory W he (n+1)) :
    NumberedHistory W he n := ⟨history.site,history.visit⟩

def NumberedHistory.toOpenNumberedHistory (history : NumberedHistory W he n) :
    OpenNumberedHistory W he (n+1) := ⟨history.site,history.visit⟩

end Holant.Pauli.Sites.Selection
