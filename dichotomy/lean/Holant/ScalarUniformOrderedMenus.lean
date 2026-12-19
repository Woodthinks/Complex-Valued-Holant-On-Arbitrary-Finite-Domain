import Holant.ScalarUniformMenus
import Holant.ScalarOrderedModel
import Holant.MachineScanBootstrap
import Holant.MachineGraph

/-! The uniform normalization uses the physical incidence order of the
arithmetic page tape. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section

namespace Holant.Oracle.Modular
open Integral Pauli.Sites.Scan Channel.Filtration Oracle.Chart.Transfer
open scoped Classical

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] {F : Alphabet D}
  {X : Type}

def graphEndIndex (G : X → Instance F) : Oracle.Index (fun x => Fin (G x).edges × Bool) :=
  (⟨fun x => (Book.fin (G x).edges).entries.length,fun x => (Book.fin (G x).edges).order⟩ :
    Oracle.Index (fun x => Fin (G x).edges)).pair (Index.fixed X Bool)

def graphPortIndex (G : X → Instance F) : Oracle.Index (fun x => Σ v, ports (G x) v) :=
  ⟨(graphEndIndex G).length,fun x => (Many.ends (G x)).trans ((graphEndIndex G).slot x)⟩

def graphScanPriority (G : Instance F) (b d : ℕ) (q : Query (ports G) b d) : ℕ :=
  Page.queryPriority (graphPortIndex (fun _ : Unit => G)) () q

omit [Fintype D] [DecidableEq D] [Nonempty D] in
theorem graphScanPriority_earlier (G : Instance F) (b d : ℕ) (a c : Σ v, ports G v)
    (j : Page.CutAddress b d) :
    graphScanPriority G b d (a,none) < graphScanPriority G b d (c,some j) :=
  Page.queryPriority_earlier (graphPortIndex (fun _ : Unit => G)) () a c j

omit [Fintype D] [Nonempty D] in
theorem loaded_scanEnds (T : Model F) (G : X → Instance F) {K : X → Type}
    [∀ x, Field (K x)] [∀ x, Fintype (K x)] (φ : ∀ x, AdjoinRoot T.poly →+* K x)
    (e : Oracle.Index K) (i : D) (z : ∀ x, (start T (φ x) (e.slot x) i (G x)).State) :
    Data.scanEnds (fun x => (start T (φ x) (e.slot x) i (G x)).loadState (z x)) =
      graphEndIndex G := rfl

namespace UniformNormalMenus
open Descent Many.Restart Pauli

theorem of_ordered_book_covers {b n : ℕ} (hb : ∀ i : F.Label,F.degree i ≤ b) (hn : 0 < n)
    {M J : FiniteForm.Menu} {E : Set ℂ} (hE : E.Finite)
    (frames : BookFrames F b n M J) (covers : BookCovers F b n M J E) :
    Nonempty (UniformNormalMenus F (fun G _k [_] y =>
      ∃ m : EmpiricalScan.NormalModel (Many.ends G) b M (bookPalette D b M J) (bookExclusions D b M J E) y,
        m.Ordered (graphScanPriority G b (Fintype.card D)) (graphScanPriority_earlier G b (Fintype.card D)))) := by
  apply from_gauged_ordered (r := n) hb (bookExclusions_finite D b M J hE)
    (fun G => graphScanPriority G b (Fintype.card D)) (fun G => graphScanPriority_earlier G b (Fintype.card D))
  intro G _ p hp k _ _ _ v hv cond X d s hnull
  obtain ⟨P,a,t,hperiod,hpalette⟩ := book_cover_gauge hn frames covers G hp hv (cond hn le_rfl) s hnull
  exact ⟨P,a,t,n,hn,le_rfl,hperiod,hpalette⟩

end UniformNormalMenus
end Holant.Oracle.Modular
