import Holant.ClassicalRouteOpenPassage

/-! Present keys compare directly as lists, independently of transport
of the types indexing the marks in an open history. -/
set_option autoImplicit false
set_option quotPrecheck false
noncomputable section

namespace Holant.Pauli.Route
open scoped Classical

def MenuMatches {A B : Type} (r : A → B → Prop) (p : List A) (q : List B) : Prop :=
  (∀ v ∈ q,∃ u ∈ p,r u v) ∧ (∀ u ∈ p,∃ v ∈ q,r u v)

theorem MenuMatches.of_present {A B C D : Type} [Fintype A] (r : C → D → Prop)
    (f : A → Option C) (q : List B) (g : B → Option D)
    (cover : (∀ b ∈ q,∀ v,g b = some v → ∃ a,Option.Rel r (f a) (some v)) ∧
      (∀ a u,f a = some u → ∃ b ∈ q,Option.Rel r (some u) (g b))) :
    MenuMatches r (Finset.univ.toList.filterMap f) (q.filterMap g) := by
  refine ⟨filterMap_cover_right_present _ _ _ _ ?_,filterMap_cover_left_present _ _ _ _ ?_⟩
  · intro b hb v hv
    obtain ⟨a,h⟩ := cover.1 b hb v hv
    exact ⟨a,by simp,h⟩
  · exact fun a _ => cover.2 a

end Holant.Pauli.Route

namespace Holant.Pauli.Sites.Selection.OpenNumberedHistory
open Matrix Channel Cook.Directed ClassicalSum.Cycle Oracle.Transfer Oracle.Chart.Transfer Route
open scoped Classical

variable {α D V K L Y : Type} [Fintype α] [DecidableEq α] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle α} {S : Set (Gate G D)} [Fintype V] [Field K] [Field L]
  {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {W : N.Selection}
  {f : ∀ v,Change.Config (Local I (fun _ => D) v) → ℂ}
  {he : ∀ p,N.e p = Equiv.refl D} {n : ℕ}
  (path : OpenNumberedHistory W he n) (name : BlockNames W (Fintype.card D))
  (H : Pauli.Physical S) (hf : W.Flat f)
  {B : Oracle.Transfer.Visits Y (Fintype.card D) (Fintype.card (D × D)) K n}
  (rows : path.ArithmeticRows B) (frame : W.Formal → SpinFrame D L)
  (ν : Descent.Place L) (ι : K →+* L)

local notation "P" => (path.spinPassage name H hf rows frame)
local notation "L₀" => (SpinPassage.passage P (matrixAlphabet D) ν.A.subtype ν.reduce ι Subtype.val_injective)

open ClassicalSum.Cycle.Transition

local notation "read₀" => (Pauli.Route.Comparison.ofSpinFrames (matrixAlphabet D)
  ν.A.subtype ν.reduce ι Subtype.val_injective).reads

theorem local_of_key_matches
    (start : MenuMatches (Transferred (read₀ (frame (path.site 0)) (frame (path.site 0))))
      (namedAnchor name H (path.site 0)).keys B.initial)
    (move : ∀ i : Fin n,MenuMatches
      (Transferred (read₀ (frame (path.site i.castSucc)) (frame (path.site i.succ))))
      ((path.visit i).named name H hf).keys (B.options i.castSucc))
    (finish : MenuMatches (Transferred (read₀ (frame (path.site (Fin.last n)))
      (frame (path.site (Fin.last n)))))
      (namedAnchor name H (path.site (Fin.last n))).keys (B.options (Fin.last n))) :
    (L₀).Local := by
  have startEq : path.completedSite 0 = path.site 0 := path.completedSite_cast 0
  have initial : MenuMatches (L₀).initial (path.schedule name H hf).initial B.initial := by
    change MenuMatches (Transferred (read₀ (frame (path.completedSite 0)) (frame (path.completedSite 0))))
      (namedAnchor name H (path.completedSite 0)).keys B.initial
    rw [startEq]
    exact start
  have steps (i : Fin (n+1)) : MenuMatches ((L₀).localRel i)
      ((path.schedule name H hf).options i) (B.options i) := by
    change MenuMatches (Transferred (read₀ (frame (path.completedSite i.castSucc))
      (frame (path.completedSite i.succ)))) (path.stepRows name H hf i).keys (B.options i)
    cases i using Fin.lastCases
    ·
      have dst : path.completedSite (Fin.last n).succ = path.site (Fin.last n) :=
        path.completedSite_last
      rw [path.stepRows_last, path.completedSite_cast, dst]
      exact finish
    · rename_i i
      have dst : path.completedSite i.castSucc.succ = path.site i.succ := path.completedSite_cast i.succ
      rw [path.stepRows_real, path.completedSite_cast, dst]
      exact move i
  exact ⟨initial.1,initial.2,fun i => (steps i).1,fun i => (steps i).2⟩

end Holant.Pauli.Sites.Selection.OpenNumberedHistory
