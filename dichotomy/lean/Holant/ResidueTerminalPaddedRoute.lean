import Holant.ResidueTerminalVisitCompiled
import Holant.ResidueTerminalRouteLimited
import Holant.MachineRouteEmptyPrefix

/-! Padded formal slots have empty starts and visits, so every prefix
after the first padded slot has an empty catalog. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Chart.Transfer
  Oracle.Transfer Oracle.Tour Oracle.Routing Many.Restart Pauli
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,DecidableEq (J x)] [∀ x,Algebra (K x) (J x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {enc : X → Word} {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}
  {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M) (L := L)
    (E := E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D
local notation "box" => Fintype.card (D × D)
local notation "ends" => (fun x => End ((S x).formalSize d))
local notation "vertex" => (fun x (s : ends x) => ((S x).formalIncidence s).1)

local notation "Q" => Data.TerminalAlphabet.VisitRequest S d d
local notation "e₀" => Pauli.Sites.Selection.matrixAlphabet D

def paddedRouteEnd (x : X) (s : ends x) : Prop :=
  ∀ i : (terminalHead model ⟨x,(S x).formalWire s⟩).U.L.I,
    slotNumber (model := model) ⟨x,(S x).formalWire s⟩ i ≠ (S x).formalSlot s

omit [(x : X) → Fintype (J x)] in
theorem padded_routeProjector (x : X) (s : ends x) (j : Fin d)
    (padded : paddedRouteEnd (model := model) x s) :
    Data.routeProjector heads.routeTable e₀ x s j = 0 := by
  have absent := heads.routeAnchor_absent x s j e₀ padded
  by_contra nonzero
  simp [Data.routeAnchor,nonzero] at absent

variable (live pure : (Data.TerminalAlphabet.VisitRequest (terminalData T G ρ e i₀ z) (Fintype.card D) (Fintype.card D)) → Prop)
  (selected : ∀ q : heads.VisitPure live pure,Key (Fintype.card D) (Fintype.card (D × D)) (J q.val.origin))

omit [(x : X) → Fintype (J x)] in
theorem padded_visit_absent_start (q : Q) (padded : paddedRouteEnd (model := model) q.origin q.start) :
    heads.visitCompiled live pure selected q = none := by
  apply heads.visit_compiled_absent live pure selected
  intro occupied
  exact occupied.1.2.1 (heads.padded_routeProjector q.origin q.start (visitSource q) padded)

omit [(x : X) → Fintype (J x)] in
theorem padded_visit_absent_finish (q : Q) (padded : paddedRouteEnd (model := model) q.origin q.finish) :
    heads.visitCompiled live pure selected q = none := by
  apply heads.visit_compiled_absent live pure selected
  intro occupied
  exact occupied.1.2.2 (heads.padded_routeProjector q.origin q.finish (visitTarget q) padded)

variable {w : ℕ} (bound : (Fintype.card D) ≤ w)
local notation "site" => (heads.routeSite bound (fun x s t a => heads.visitCompiled live pure selected ⟨x,s,t,a⟩))

omit [(x : X) → Fintype (J x)] [(x : X) → DecidableEq (J x)] in
theorem padded_site_initial (x : X) (s : ends x) (padded : paddedRouteEnd (model := model) x s) :
    (site x).initial s = [] := by
  simp [routeSite,Data.TerminalAlphabet.independentRouteTable,heads.routeAnchor_absent x s _ e₀ padded]

omit [(x : X) → Fintype (J x)] in
theorem padded_site_options_start (x : X) (s t : ends x) (padded : paddedRouteEnd (model := model) x s) :
    (site x).options s t = [] := by
  simp [routeSite,Data.TerminalAlphabet.independentRouteTable]
  intro a _
  exact heads.padded_visit_absent_start live pure selected ⟨x,s,t,a⟩ padded

omit [(x : X) → Fintype (J x)] in
theorem padded_site_options_finish (x : X) (s t : ends x) (padded : paddedRouteEnd (model := model) x t) :
    (site x).options s t = [] := by
  simp [routeSite,Data.TerminalAlphabet.independentRouteTable]
  intro a _
  exact heads.padded_visit_absent_finish live pure selected ⟨x,s,t,a⟩ padded

omit [(x : X) → Fintype (J x)] in
theorem padded_route_initial_prefix (x : X) (p : Oracle.Tour.Path ((S x).formalSize d))
    (padded : paddedRouteEnd (model := model) x (p.position 0)) (j : Fin (p.steps+2)) :
    ((site x).data p).schedule.run.names j = [] := by
  apply Oracle.Routing.Plan.names_empty_after_initial
  exact heads.padded_site_initial live pure selected bound x _ padded

omit [(x : X) → Fintype (J x)] in
theorem padded_route_later_prefix (x : X) (p : Oracle.Tour.Path ((S x).formalSize d))
    (i : Fin (p.steps+1)) (padded : paddedRouteEnd (model := model) x (p.position i))
    (j : Fin (p.steps+2)) (after : i.val < j.val) :
    ((site x).data p).schedule.run.names j = [] := by
  refine Oracle.Transfer.Schedule.names_empty_after_option ((site x).data p).schedule i ?_ j after
  exact heads.padded_site_options_start live pure selected bound x _ _ padded

omit [(x : X) → Fintype (J x)] in
/-- The first transition that enters a padded slot already has an
empty menu, so the catalog at that slot is empty as well. -/
theorem padded_route_from_position (x : X) (p : Oracle.Tour.Path ((S x).formalSize d))
    (k : Fin (p.steps+1)) (padded : paddedRouteEnd (model := model) x (p.position k))
    (j : Fin (p.steps+2)) (after : k.val ≤ j.val) :
    ((site x).data p).schedule.run.names j = [] := by
  by_cases start : k.val = 0
  · have eq : k = 0 := Fin.ext start
    subst k
    exact heads.padded_route_initial_prefix live pure selected bound x p padded j
  · let i : Fin (p.steps+1) := ⟨k.val-1,by omega⟩
    have lt : i.val < p.steps := by dsimp [i]; omega
    have next : finRotate (p.steps+1) i = k := by
      rw [finRotate_of_lt lt]
      apply Fin.ext
      dsimp [i]
      omega
    refine Oracle.Transfer.Schedule.names_empty_after_option ((site x).data p).schedule i ?_ j (by dsimp [i]; omega)
    change (site x).options (p.position i) (p.position (finRotate _ i)) = []
    rw [next]
    exact heads.padded_site_options_finish live pure selected bound x _ _ padded

end Holant.Oracle.Modular.TerminalProjectors
