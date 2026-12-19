import Holant.ScalarNullary
import Holant.MachineScanOrdered

/-! The empirical normal form can use the very same probe order as
the numerical scan. Forgetting comparisons within each class of
probes recovers the scan data consumed by the normal form library. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace Holant.Pauli
open Matrix Channel Cook.Directed
open scoped Classical
namespace Sites
open Conditional Replay Slot Change Assembly Filtration.Spectra
namespace Scan
open Slot.Array MatchedSpace

variable {α C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] [Fintype V]
  {G : Bundle C} {S : Set (Gate G D)} {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {B : (Σ v,I v) → Type} [∀ p,Fintype (B p)] [∀ p,Nonempty (B p)] [∀ p,DecidableEq (B p)]
  {N : Sites S I B} {f : ∀ v,Config (Local I B v) → ℂ}
  {A : Audience α D} {R : ∀ p,Placement α D (B p)} {n : ℕ} {Z : Set ℂ}
  {H : Physical S} {ha : N.Observes f n Z A R} {b d : ℕ} {U W : N.Scan}

def Layout.unordered (T : Layout N b d) : Layout N b d where
  port := T.port
  size := T.size
  priority q := if q.2.isNone then 0 else 1
  earlier _ _ _ := by simp

theorem Step.unordered {T : Layout N b d} (h : Step H ha T U W) :
    Step H ha T.unordered U W := by
  rcases h with ⟨p,hp,h⟩ | ⟨hn,hf,hU,L,q,hq,i,m,e,ht,K,hK,h⟩
  · exact Or.inl ⟨p,⟨hp.1,by simp [Layout.unordered]⟩,h⟩
  · refine Or.inr ⟨hn,hf,hU,L,q,⟨hq.1,?_⟩,i,m,e,ht,K,hK,h⟩
    intro r hr
    obtain ⟨j,l,f',_,_⟩ := hr
    simpa only [Layout.unordered,e,f',Option.isNone_some,Bool.false_eq_true,ite_false]
      using (show 1 ≤ 1 from le_rfl)

theorem Chain.unordered {T : Layout N b d} {k : ℕ} (h : Chain H ha T U W k) :
    Chain H ha T.unordered U W k := by
  induction h with
  | start h => exact .start h
  | next _ step h ih => exact .next ih step.unordered h

end Scan
end Sites
end Holant.Pauli

namespace Holant.Many.Restart.Data
open Pauli Cook.Directed Channel.Filtration
open Channel.Filtration.Physical (Input)
open Pauli.Sites.Selection (filteredAt)
open Pauli.Sites.Scan
open scoped Classical

variable {C D W k : Type} [Field k] [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  [Nonempty D] [Fintype W] [DecidableEq W] {I : W → Type}
  [∀ u,Fintype (I u)] [∀ u,DecidableEq (I u)]
  {v : Descent.Place k} {pin : (Σ u,I u) ≃ C × Bool} {X : Input v.A D I}

def orderedLayout (d : Data v pin X) {b : ℕ} (hb : ∀ u,Fintype.card (I u) ≤ b)
    (priority : Query I b (Fintype.card D) → ℕ)
    (earlier : ∀ a c k,priority (a,none) < priority (c,some k)) :
    Layout d.sites b (Fintype.card D) :=
  { d.scanLayout hb with priority := priority, earlier := earlier }

theorem empiricalScan_ordered (d : Data v pin X) {b : ℕ} (hb : ∀ u,Fintype.card (I u) ≤ b)
    (priority : Query I b (Fintype.card D) → ℕ)
    (earlier : ∀ a c k,priority (a,none) < priority (c,some k)) :
    ∃ s : EmpiricalScan d b,
      Chain d.valid (Sites.Observes.gather d.sites (filteredAt s.r s.w)
        (Sites.budget (Fintype.card D) b) (spectra D b) (ReplayOp.position D))
        (d.orderedLayout hb priority earlier) s.initial s.terminal s.steps ∧
      s.terminal.Idle (d.sites.observers (filteredAt s.r s.w) (Sites.budget (Fintype.card D) b)
        (spectra D b) (ReplayOp.position D)) (ReplayOp.position D)
        (d.orderedLayout hb priority earlier) (filteredAt s.r s.w) ∧
      ∀ t u,IsEmpty (I u) → s.r.updated s.adjusted t u = 1 := by
  obtain ⟨r,hn⟩ := d.sites.toral_with_nullary_one d.valid
  obtain ⟨w,hw,hf⟩ := d.empirical r hb
  choose z hz hs using fun u => r.correction (w u) d.valid (d.directions r) (hw u) (hb u)
  obtain ⟨U,Y,k,ha,hc,hl,hr,hi,hu,he⟩ := Sites.Scan.run d.valid hf
    (Sites.Observes.gather d.sites (filteredAt r w) _ _ (ReplayOp.position D))
    (d.orderedLayout hb priority earlier)
  obtain ⟨T,hT⟩ := Y.selection.diagonalize r d.valid
  let s : EmpiricalScan d b := ⟨hb,r,w,z,hw,hz,hs,hf,U,Y,k,ha,hc.unordered,hl,hr,hu,he,T,hT⟩
  exact ⟨s,hc,hi,fun t u h => Sites.Toral.updated_nullary_one d.sites r s.adjusted t u h (hn u h)⟩

end Holant.Many.Restart.Data
