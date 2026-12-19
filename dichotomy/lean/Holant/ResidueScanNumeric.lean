import Holant.ResidueScanInitial
import Holant.MachineScanCanonical
import Holant.MachineScanRename

/-! Canonical numerical outcomes depend only on the local read.
Padding and a cut containing the probed slot are disabled. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace Holant.Oracle.Chart.Transfer.Page
open Matrix Pauli.Change Oracle.Chart
open scoped Classical

variable {D K Ω I : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  [Field K] [Field Ω] [Algebra K Ω] [Fintype I] [DecidableEq I]

def computedLabel (m : ℕ) (i : I) (C : Copy (I → D) K) (f : (I → D) → K)
    (P : Matrix D D K) : Copy D K :=
  if h : ∃ Q, Nonempty (LabelData m (readOne (fun _ : I => D) i) Ω C f P Q)
  then Classical.choose h else 0

theorem computedLabel_spec {m : ℕ} {i : I} {C : Copy (I → D) K} {f : (I → D) → K}
    {P : Matrix D D K} {Q : Copy D K}
    (h : Nonempty (LabelData m (readOne (fun _ : I => D) i) Ω C f P Q)) :
    computedLabel (Ω := Ω) m i C f P = Q := by
  have ex : ∃ Q, Nonempty (LabelData m (readOne (fun _ : I => D) i) Ω C f P Q) := ⟨Q,h⟩
  rw [computedLabel,dite_eq_left ex]
  exact (Classical.choice (Classical.choose_spec ex)).unique (Classical.choice h)

def computedCut (d : ℕ) (i : I) (C T U : Copy (I → D) K) (f : (I → D) → K)
    (P : Matrix D D K) : Copy D K :=
  if h : ∃ Q, Observed d (Purify.array (readOne (fun _ : I => D) i) C T U f) P Q
  then Classical.choose h else 0

theorem computedCut_spec {d : ℕ} {i : I} {C T U : Copy (I → D) K} {f : (I → D) → K}
    {P : Matrix D D K} {Q : Copy D K}
    (h : Observed d (Purify.array (readOne (fun _ : I => D) i) C T U f) P Q) :
    computedCut d i C T U f P = Q := by
  have ex : ∃ Q, Observed d (Purify.array (readOne (fun _ : I => D) i) C T U f) P Q := ⟨Q,h⟩
  rw [computedCut,dite_eq_left ex]
  exact (Classical.choose_spec ex).unique h

end Holant.Oracle.Chart.Transfer.Page

namespace Holant.Pauli.Sites.Scan
open Matrix Channel Cook.Directed Oracle.Chart Oracle.Chart.Transfer
open Conditional Replay Slot Change Assembly Slot.Array
open scoped Classical

variable {C D V K Ω : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  [Fintype V] [Field K] [Field Ω] [Algebra K Ω]
  {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {G : Bundle C} {S : Set (Gate G D)} {N : Sites S I (fun _ => D)}
  {n b d : ℕ} (port : ∀ v,I v ↪ Fin b) (other : (Σ v,I v) → (Σ v,I v))
  (q : Pages I D K d) (f : ∀ v,(I v → D) → K) (P : (Σ v,I v) → Matrix D D K)

def copyInput (v : V) : Page.Copy (I v → D) K :=
  BasisMap.vertexGate fun i : I v => (q ⟨v,i⟩).copy

def singleInput (a : Σ v,I v) (k : Fin d) : Page.Copy (I a.1 → D) K :=
  BasisMap.vertexGate fun i : I a.1 => (q ⟨a.1,i⟩).mask (if i = a.2 then [k] else [])

def maskInput (v : V) (m : Finset (Fin b × Fin d)) : Page.Copy (I v → D) K :=
  BasisMap.vertexGate fun i : I v => (q ⟨v,i⟩).mask
    ((List.finRange d).filter fun k => decide ((port v i,k) ∈ m))

def numericLabel (r : Σ v,I v) : Page.Proposal (Σ v,I v) D K d :=
  let M := Page.computedLabel (Ω := Ω) n r.2 (copyInput q r.1) (f r.1) (P r)
  ⟨decide ((q r).copy ≠ M),r,other r,Page.whole M⟩

def validCut (r : Σ v,I v) (k : Fin d) (m : Finset (Fin b × Fin d)) : Prop :=
  k.val < (q r).count ∧ (port r.1 r.2,k) ∉ m

def numericCut (r : Σ v,I v) (k : Fin d) (m : Finset (Fin b × Fin d)) :
    Page.Proposal (Σ v,I v) D K d :=
  if validCut port q r k m then
    let M := Page.computedCut d r.2 (copyInput q r.1)
      (singleInput q r k) (maskInput port q r.1 m) (f r.1) (P r)
    Page.cutProposal (X := Unit) (q := fun _ => q r) (u := fun _ => r) (v := fun _ => other r)
      (fun _ => k) (fun _ => M) ()
  else ⟨false,r,other r,q r⟩

variable {q port}
variable {W : N.Scan} {a : Σ v,I v} {T : Layout N b d} {k : Fin d}
  {m : Finset (Fin b × Fin d)}

omit [DecidableEq D] [Field K] in
theorem validCut_iff (count : (q a).count = Fintype.card (W.slot a).U.L.I) :
    validCut T.port q a k m ↔
      ∃ i : (W.slot a).U.L.I, k = T.label W (p := a) i ∧
        (⟨a.2,i⟩ : W.selection.Positions a.1) ∉ T.mask W a.1 m := by
  rw [validCut,count]
  constructor
  · rintro ⟨bound,avoid⟩
    obtain ⟨i,e⟩ := Depicts.index (L := W.slot a) bound
    have tag : k = T.label W (p := a) i := Fin.ext e
    refine ⟨i,tag,fun h => avoid ?_⟩
    rw [tag]
    exact (Finset.mem_filter.mp h).2
  · rintro ⟨i,rfl,avoid⟩
    exact ⟨(W.slot a).range i,fun h => avoid (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)⟩

end Holant.Pauli.Sites.Scan
