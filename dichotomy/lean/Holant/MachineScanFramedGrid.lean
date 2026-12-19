import Holant.MachineScanFramedPath
import Holant.MachineScanGridView
import Holant.MachineScanPairedInitial
import Holant.MachineScanLocalFrames

/-! A local scan probe reads the product of the three page masks at a
vertex, and its successful update uses that same chart. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace Holant.Channel.Filtration.ReplayOp.View
open Matrix Channel Pauli Descent Oracle.Chart.Transfer
open scoped Classical Kronecker

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Nonempty D]

def ofIsometry (U : Channel.Op D) (h : Uᴴ * U = 1) : View ℂ D :=
  ⟨⟨U,Uᴴ,mul_eq_one_comm.mp h,h⟩,0⟩

omit [Nonempty D] in
theorem ofIsometry_isometry (U : Channel.Op D) (h : Uᴴ * U = 1) :
    (ofIsometry U h).Isometry := rfl

def portProduct (U : I → View ℂ D) : View ℂ (I → D) :=
  let B := BasisMap.product (fun i => BasisMap.fromUnit (U i).g)
  ⟨⟨B.u,B.v,B.uv,B.vu⟩,0⟩

omit [Nonempty D] in
theorem portProduct_isometry (U : I → View ℂ D) (h : ∀ i,(U i).Isometry) :
    (portProduct U).Isometry := by
  change Change.kron (fun i => (U i).g.inv) = (Change.kron fun i => (U i).g.val)ᴴ
  rw [Change.kron_star]
  exact congrArg Change.kron (funext h)

theorem portProduct_split (U : I → View ℂ D) (i : I) :
    (portProduct U).g.val.submatrix (Change.readOne (fun _ : I => D) i).symm
      (Change.readOne (fun _ : I => D) i).symm =
      (U i).g.val ⊗ₖ (portProduct fun j : Change.Other i => U j.val).g.val :=
  BasisMap.product_split (fun j => BasisMap.fromUnit (U j).g) i

end Holant.Channel.Filtration.ReplayOp.View

namespace Holant.Oracle.Chart.Transfer
open Matrix Channel Pauli Channel.Filtration Channel.Filtration.ReplayOp Descent
open scoped Classical Kronecker

variable {I D E K Ω : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Nonempty D]
  [Fintype E] [DecidableEq E] [Field K] [Field Ω] {π : Place Ω} {ρ : K →+* Ω}

omit [DecidableEq D] [Nonempty D] in
open Oracle.Chart.Weyl in
theorem vertexGate_mul (F G : I → Channel.Op (D × D)) :
    BasisMap.vertexGate (fun i => F i * G i) = BasisMap.vertexGate F * BasisMap.vertexGate G := by
  unfold BasisMap.vertexGate
  rw [Matrix.submatrix_mul_equiv (kron F) (kron G) _ (Assembly.zip (fun _ : I => D) (fun _ : I => D)) _,
    kron_mul]

omit [DecidableEq I] [Fintype D] [DecidableEq D] [Nonempty D] in
theorem vertexGate_pair (U : I → Channel.Op D) :
    BasisMap.vertexGate (fun i => U i ⊗ₖ U i) =
      Change.kron U ⊗ₖ Change.kron U := by
  ext ⟨x,y⟩ ⟨z,w⟩
  change (∏ i, U i (x i) (z i) * U i (y i) (w i)) = _
  exact Finset.prod_mul_distrib

omit [Nonempty D] in
theorem vertexGate_conj (a : I → View ℂ D) (M : I → Channel.Op (D × D)) :
    BasisMap.vertexGate (fun i => Controlled.conj ((a i).pair (a i)).g (M i)) =
      Controlled.conj ((View.portProduct a).pair (View.portProduct a)).g (BasisMap.vertexGate M) := by
  change BasisMap.vertexGate (fun i => ((a i).g.val ⊗ₖ (a i).g.val) * M i *
    ((a i).g.inv ⊗ₖ (a i).g.inv)) =
    (Change.kron (fun i => (a i).g.val) ⊗ₖ Change.kron (fun i => (a i).g.val)) *
      BasisMap.vertexGate M *
      (Change.kron (fun i => (a i).g.inv) ⊗ₖ Change.kron (fun i => (a i).g.inv))
  rw [vertexGate_mul,vertexGate_mul,vertexGate_pair,vertexGate_pair]

omit [Nonempty D] in
theorem ChartFrame.vertexGate (a : I → ChartFrame D E Ω)
    {M : I → Channel.Op (D × D)} {A : I → Matrix (E × E) (E × E) K}
    (h : ∀ i, (a i).Holds π ρ (M i) (A i)) :
    ((BasisMap.product fun i => (a i).numeric).pair (BasisMap.product fun i => (a i).numeric)).Holds π ρ
      (Controlled.conj ((View.portProduct fun i => (a i).source).pair
        (View.portProduct fun i => (a i).source)).g (BasisMap.vertexGate M)) (BasisMap.vertexGate A) := by
  rw [← vertexGate_conj]
  exact BasisMap.Holds.vertexGate h

end Holant.Oracle.Chart.Transfer

namespace Holant.Pauli.Sites.Scan
open Matrix Channel Cook.Directed Oracle.Chart.Transfer
open Channel.Filtration Channel.Filtration.ReplayOp Descent
open Conditional Replay Slot Change Assembly Slot.Array
open scoped Classical Kronecker

variable {α C D V E K Ω : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  [Nonempty D] [Fintype V] [Fintype E] [DecidableEq E] [Field K] [Field Ω]
  {G : Bundle C} {S : Set (Gate G D)} {I : V → Type}
  [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)] {N : Sites S I (fun _ => D)}
  {f : ∀ v, Config (Local I (fun _ => D) v) → ℂ}
  {A : Audience α D} {R : (Σ v,I v) → Placement α D D}
  {d n b : ℕ} {Z : Set ℂ} {π : Place Ω} {ρ : K →+* Ω}
  {a : (Σ v,I v) → ChartFrame D E Ω} {W : N.Scan} {v : V} {t : I v}
  {q : Pages I E K d}

theorem framed_initial {P : (Σ v,I v) → Matrix E E K}
    (shape : ∀ p, Fintype.card (W.slot p).U.J = 1 ∧ Fintype.card (W.slot p).U.L.I = 1)
    (compare : ∀ p, (a p).numeric.Holds π ρ (Controlled.conj (a p).source.g (N.active p)) (P p)) :
    FramedRealizes π ρ a W (fun p => Page.whole (d := d) (P p ⊗ₖ P p)) := by
  intro p
  apply FramedDepicts.initial (shape p).2 (shape p).1
  unfold ChartFrame.Holds
  rw [(a p).source.product (a p).source]
  exact (compare p).kronecker_self

theorem framed_grid_view (h : FramedRealizes π ρ a W q)
    (m : Finset (Positions (W.selection.grids v))) (l : I v → List (Fin d))
    (nodup : ∀ i, (l i).Nodup)
    (keys : ∀ i, Depicts.portion (W.slot ⟨v,i⟩) (l i) = subset (W.selection.grids v) m i) :
    ((BasisMap.product fun i : I v => (a ⟨v,i⟩).numeric).pair
      (BasisMap.product fun i : I v => (a ⟨v,i⟩).numeric)).Holds π ρ
      (Controlled.conj ((View.portProduct fun i : I v => (a ⟨v,i⟩).source).pair
        (View.portProduct fun i : I v => (a ⟨v,i⟩).source)).g ((grid (W.selection.grids v)).gate m))
      (BasisMap.vertexGate fun i : I v => (q ⟨v,i⟩).mask (l i)) := by
  have masks (i : I v) : (a ⟨v,i⟩).Holds π ρ
      ((W.selection.grids v i).gate (subset (W.selection.grids v) m i)) ((q ⟨v,i⟩).mask (l i)) :=
    keys i ▸ (h ⟨v,i⟩).mask (l i) (nodup i)
  exact (operator (W.selection.grids v) m).symm ▸ ChartFrame.vertexGate (fun i : I v => a ⟨v,i⟩) masks

theorem framed_padded_grid_view (h : FramedRealizes π ρ a W q)
    (T : Layout N b d) (m : Finset (Fin b × Fin d)) :
    ((BasisMap.product fun i : I v => (a ⟨v,i⟩).numeric).pair
      (BasisMap.product fun i : I v => (a ⟨v,i⟩).numeric)).Holds π ρ
      (Controlled.conj ((View.portProduct fun i : I v => (a ⟨v,i⟩).source).pair
        (View.portProduct fun i : I v => (a ⟨v,i⟩).source)).g
        ((grid (W.selection.grids v)).gate (T.mask W v m)))
      (BasisMap.vertexGate fun i : I v => (q ⟨v,i⟩).mask (maskAddresses T m i)) :=
  framed_grid_view h _ _ (fun _ => (List.nodup_finRange _).filter _) (mask_addresses_match (U := W) T m)

variable (H : Physical S) (ha : N.Observes f n Z A R) (checked : W.selection.Scanned A R)
  {i : (W.slot ⟨v,t⟩).U.L.I} {s : Finset (W.selection.Positions v)}
  {ht : (⟨t,i⟩ : W.selection.Positions v) ∉ s}

theorem Entry.framed_cut_page (E₀ : W.Entry A R f v t i s ht)
    (depict : FramedDepicts π ρ (a ⟨v,t⟩) (W.slot ⟨v,t⟩) (q ⟨v,t⟩))
    {k : Fin d} (address : k.val = (W.slot ⟨v,t⟩).tag i)
    {U : N.Numbered ⟨v,t⟩} (next : E₀.NewSlot H ha checked U)
    {M : Page.Copy E K}
    (w : (a ⟨v,t⟩).Holds π ρ (Center.exchangeGate E₀.M) M)
    (square : (a ⟨v,t⟩).Holds π ρ
      (Register.control (MatchedSpace.block E₀.M) (MatchedSpace.block E₀.M)) (M * M))
    (grow : Fintype.card (W.slot ⟨v,t⟩).U.J < E₀.M.n ↔ (q ⟨v,t⟩).copy ≠ M * M) :
    FramedDepicts π ρ (a ⟨v,t⟩) U
      (if (q ⟨v,t⟩).copy ≠ M * M then Page.whole (M * M) else (q ⟨v,t⟩).split k M) := by
  rcases next with ⟨hn,rfl⟩ | ⟨e,he,q',ready,drop,rfl⟩
  · rw [ite_eq_left (grow.mp hn)]
    exact FramedDepicts.reset H E₀.labeled (ha.full ⟨v,t⟩) square
  · have hc : E₀.M.n = Fintype.card (W.slot ⟨v,t⟩).U.J := by
      simpa using Fintype.card_congr e
    have hn : ¬ (q ⟨v,t⟩).copy ≠ M * M := fun h => (grow.mpr h).ne hc.symm
    rw [ite_eq_right hn]
    have step : (a ⟨v,t⟩).Holds π ρ ((Slot.Grid.splitter i E₀.M e q').nextGrid.gate {none}) M := by
      exact (Slot.Grid.split_gate i E₀.M e q').symm ▸ w
    exact depict.split address (checked ⟨v,t⟩) (Slot.Grid.splitter i E₀.M e q') ready drop step

end Holant.Pauli.Sites.Scan
