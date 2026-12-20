import Holant.ResidueTerminalOpenHistoryOfVisits
import Holant.ResidueTerminalRouteProduction

/-! Nonempty menus recover a physical history for every prefix that
still contributes, including its last cyclic step. -/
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

omit [(x : X) → Fintype (J x)]

theorem trial_prefix_history (path : Oracle.Tour.Path ((S x).formalSize d))
    (last : Fin (path.steps+1)) (initial : ((site).data path).initial ≠ [])
    (options : ∀ k : Fin last.val,
      ((site).data path).options ⟨k.val,by omega⟩ ≠ []) :
    ∃ history : Pauli.Sites.Selection.OpenNumberedHistory W (fun _ => rfl) last.val,
      ∀ i,routeFormalEnd (model := model) x (history.site i) = path.position ⟨i.val,by omega⟩ := by
  obtain ⟨key,hkey⟩ := List.exists_mem_of_ne_nil _ initial
  obtain ⟨j,used,present⟩ := List.mem_filterMap.mp hkey
  apply heads.open_physical_history_of_present_keys joint pure selected x path last j
    ((Data.TerminalAlphabet.mem_labels heads.P _ _).mp used) ⟨key,present⟩
  intro k
  have hp : k.val < path.steps := by omega
  have hk := options k
  change (site).options (path.position ⟨k.val,by omega⟩)
    (path.position (finRotate _ ⟨k.val,by omega⟩)) ≠ [] at hk
  rw [show finRotate (path.steps+1) (⟨k.val,by omega⟩ : Fin (path.steps+1)) =
    ⟨k.val+1,by omega⟩ from by rw [finRotate_of_lt hp]] at hk
  obtain ⟨value,hvalue⟩ := List.exists_mem_of_ne_nil _ hk
  obtain ⟨labels,_,chosen⟩ := List.mem_filterMap.mp hvalue
  exact ⟨labels,value,chosen⟩

theorem trial_cycle_history (path : Oracle.Tour.Path ((S x).formalSize d))
    (initial : ((site).data path).initial ≠ []) (options : ∀ k,((site).data path).options k ≠ []) :
    ∃ history : Pauli.Sites.Selection.OpenNumberedHistory W (fun _ => rfl) (path.steps+1),
      ∀ i,routeFormalEnd (model := model) x (history.site i) =
        Oracle.Transfer.Local.cyclePosition path i := by
  obtain ⟨key,hkey⟩ := List.exists_mem_of_ne_nil _ initial
  obtain ⟨j,used,present⟩ := List.mem_filterMap.mp hkey
  obtain ⟨first,firstCode⟩ := heads.routeAnchor_present_formal x (path.position 0) j
    ((Data.TerminalAlphabet.mem_labels heads.P _ _).mp used) key present
  apply heads.cycleOpen_physical_history_of_occupied_steps joint x path first firstCode
  intro k
  obtain ⟨value,hvalue⟩ := List.exists_mem_of_ne_nil _ (options k)
  obtain ⟨labels,_,chosen⟩ := List.mem_filterMap.mp hvalue
  refine ⟨labels,?_⟩
  by_contra absent
  have h := heads.visit_compiled_absent (heads.visitCompressedLive joint) pure selected
    ⟨x,path.position k,path.position (finRotate _ k),labels⟩ absent
  have bad : some value = none := chosen.symm.trans h
  cases bad

end Holant.Oracle.Modular.TerminalProjectors
