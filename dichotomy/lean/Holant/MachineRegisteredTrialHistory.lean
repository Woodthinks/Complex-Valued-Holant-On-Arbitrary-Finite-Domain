import Holant.ResidueTerminalOpenHistoryOfVisits
import Holant.ResidueTerminalRouteProduction
import Holant.ClassicalRegisteredMenu

/-! An inhabited arithmetic batch has actual closed histories. The cyclic
end is identified on the physical network by injectivity of the code. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 650000
noncomputable section
namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Channel.Filtration.Data Oracle.Chart Oracle.Chart.Transfer
  Oracle.Transfer Oracle.Tour Oracle.Book Many.Restart Pauli
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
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
local notation "Q" => Data.TerminalAlphabet.VisitRequest S d d
local instance : NeZero d := ⟨Fintype.card_ne_zero⟩



variable (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst)
    heads.P heads.guardedSlot)
  {w : ℕ} (bound : (Fintype.card D) ≤ w) (pure : Data.TerminalAlphabet.VisitRequest (terminalData T G ρ e i₀ z) (Fintype.card D) (Fintype.card D) → Prop)
  (selected : ∀ q : heads.VisitPure (heads.visitCompressedLive joint) pure,
    Key (Fintype.card D) (Fintype.card (D × D)) (J q.val.origin))
  (x : X)

local notation "site" => (heads.routeSite bound (fun x s t a =>
  heads.visitCompiled (heads.visitCompressedLive joint) pure selected ⟨x,s,t,a⟩) x)
local notation "W" => (model x).model.scan.Selection

omit [(x : X) → Fintype (J x)] in
theorem trial_histories (guide : Oracle.Tour.Guide ((S x).formalSize d) d)
    (π : Equiv.Perm (Fin (Fintype.card (D × D)) × Fin (Fintype.card (D × D))))
    (inh : ((site).batchRegrouped guide π).inhabited) (q : Fin guide.tickets.length) :
    let path := guide.routeAt q
    ∃ history : Pauli.Sites.Selection.NumberedHistory W (fun _ => rfl) path.steps,
      (∀ i : Fin (path.steps+1),routeFormalEnd (model := model) x (history.site i.castSucc) =
        path.position i) ∧ history.site (Fin.last (path.steps+1)) = history.site 0 := by
  intro path
  obtain ⟨initial,options⟩ := Oracle.Transfer.Site.menus_of_inhabited site guide π inh q
  obtain ⟨key,hkey⟩ := List.exists_mem_of_ne_nil _ initial
  obtain ⟨j,used,present⟩ := List.mem_filterMap.mp hkey
  obtain ⟨first,firstCode⟩ := heads.routeAnchor_present_formal x (path.position 0) j
    ((Data.TerminalAlphabet.mem_labels heads.P _ _).mp used) key present
  obtain ⟨history,siteCodes,last⟩ := heads.closed_physical_history_of_occupied_steps
    joint x path first firstCode (by
      intro k
      obtain ⟨key,hkey⟩ := List.exists_mem_of_ne_nil _ (options k)
      obtain ⟨labels,_,chosen⟩ := List.mem_filterMap.mp hkey
      refine ⟨labels,?_⟩
      by_contra absent
      have h := heads.visit_compiled_absent (heads.visitCompressedLive joint) pure selected
        ⟨x,path.position k,path.position (finRotate _ k),labels⟩ absent
      have bad : some key = none := chosen.symm.trans h
      cases bad)
  exact ⟨history,siteCodes,routeFormalEnd_injective (model := model) x
    (last.trans (siteCodes 0).symm)⟩

end Holant.Oracle.Modular.TerminalProjectors
