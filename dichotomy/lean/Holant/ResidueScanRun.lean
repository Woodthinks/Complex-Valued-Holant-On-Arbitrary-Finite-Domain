import Holant.ResidueScanBatches

/-! The fixed numerical iteration reaches the specific terminal model
chosen by the ordered normal form. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section

namespace Holant.Many.Restart.EmpiricalScan.NormalModel.Playback
open Matrix Pauli Cook.Directed Channel Channel.Filtration Descent
open Oracle.Chart Oracle.Chart.Transfer
open Channel.Filtration.ReplayOp
open Channel.Filtration.Physical (Input)
open Pauli.Sites.Selection (filteredAt)
open Pauli.Sites.Scan Conditional Replay Slot Change Assembly Slot.Array
open scoped Classical Kronecker

variable {C D W k K : Type} {I : W → Type} [Field k] [Field K] [Algebra K k] [Fintype K]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  [Fintype W] [DecidableEq W] [∀ w,Fintype (I w)] [∀ w,DecidableEq (I w)]
  {pin : (Σ u,I u) ≃ C × Bool} {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ}
  {extra : Set ℂ} {y : Input k D I} {n : NormalModel pin b M L extra y}
  (P : n.Playback) (u : Physical.Group k C D) (t : Input K D I)

local notation "f" => filteredAt n.scan.r n.scan.w
local notation "d" => Fintype.card D
local notation "budget" => Sites.budget (Fintype.card D) b
local notation "Obs" => Sites.observers n.restart.sites f budget (spectra D b) (ReplayOp.position D)

variable {a : W → k} (live : ∀ w,a w ≠ 0)
  (actual : ∀ w, algebraMap K k ∘ t w = a w •
    Local.action (Local.plain (Physical.atVertex pin u w * n.empiricalGauge w))
      (reduce n.place n.empiricalPrimal w))
  (A : (Σ v,I v) → Matrix D D K)
  (initial : ∀ p,(P.frame u p).numeric.Holds n.place (algebraMap K k)
    (Controlled.conj (P.src p).g (n.restart.sites.active p)) (A p))
  (order : Oracle.Index (fun _ : Unit => Σ v,I v))

def scanPages (j : ℕ) : Pages I D K d :=
  ((givenAdvance (labelBatch (n := n) t A order) (cutBatch (n := n) t A order))^[j])
    (fun p => Page.whole (A p ⊗ₖ A p))

abbrev scanClock : ℕ := order.length () * Sites.scanLimit d

variable (ordered : n.Ordered (Page.queryPriority order ())
  (Page.queryPriority_earlier order ()))

include live actual initial ordered in
theorem scan_at (j : ℕ) :
    ∃ W₀ : n.restart.sites.Scan, W₀.selection.Scanned Obs (ReplayOp.position D) ∧
      FramedRealizes n.place (algebraMap K k) (P.frame u) W₀ (scanPages (n := n) t A order j) := by
  obtain ⟨chain,idle⟩ := ordered
  let p₀ := (n.restart.scanLayout n.scan.arity).port
  let w₀ : (Σ v,I v) → Fintype.card D ≤ d := fun _ => le_rfl
  let labels := labelBatch (n := n) t A order
  let cuts := cutBatch (n := n) t A order
  have reads := P.reads_ordered u t live actual A initial order
  have start := framed_initial (P := A) («d» := d) n.scan.atomic initial
  have physical : ∀ p,n.restart.sites.e p = Equiv.refl D := (physical_edge (n := n))
  have paired := P.frame_paired u
  by_cases h : j ≤ n.scan.steps
  · exact FramedReads.prefix order p₀ w₀ labels cuts reads chain h start paired physical
  · exact ⟨n.scan.terminal,n.scan.scanned,
      FramedReads.padded order p₀ w₀ labels cuts reads chain (Nat.le_of_not_ge h) start paired physical idle⟩

include live actual initial ordered in
theorem scan_terminal :
    FramedRealizes n.place (algebraMap K k) (P.frame u) n.scan.terminal
      (scanPages (n := n) t A order (scanClock (D := D) order)) := by
  obtain ⟨chain,idle⟩ := ordered
  let p₀ := (n.restart.scanLayout n.scan.arity).port
  let w₀ : (Σ v,I v) → Fintype.card D ≤ d := fun _ => le_rfl
  let labels := labelBatch (n := n) t A order
  let cuts := cutBatch (n := n) t A order
  have reads := P.reads_ordered u t live actual A initial order
  have start := framed_initial (P := A) («d» := d) n.scan.atomic initial
  have size : Fintype.card (Σ v,I v) = order.length () :=
    (Fintype.card_congr (order.slot ())).trans (Fintype.card_fin _)
  have bound : n.scan.steps ≤ scanClock (D := D) order := by simpa only [scanClock,size] using n.scan.bound
  exact FramedReads.padded order p₀ w₀ labels cuts reads chain bound start
    (P.frame_paired u) (physical_edge (n := n)) idle

include live actual initial ordered in
theorem scan_capacity (j : ℕ) (a : Σ v,I v) :
    ((scanPages (n := n) t A order j) a).count ≤ d := by
  obtain ⟨W₀,_,holds⟩ := P.scan_at u t live actual A initial order ordered j
  exact (holds a).count.le.trans (W₀.slot a).U.capacity

end Holant.Many.Restart.EmpiricalScan.NormalModel.Playback
