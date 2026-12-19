import Holant.MachineScanFramedGrid
import Holant.ResiduePhaseCommutation

/-! An incidence gauge may be inserted for a local probe and removed
from the updated page under the same commutation certificate. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace Holant.Oracle.Chart.Transfer
open Matrix Channel.Filtration Channel.Filtration.ReplayOp Descent
open scoped Classical Kronecker

variable {D E K Ω : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  [Field K] [Field Ω]
  {π : Place Ω} {ρ : K →+* Ω}

theorem BasisMap.Holds.add_commuting_change {a : BasisMap D E Ω} (g : (Matrix D D Ω)ˣ)
    {A : Channel.Op D} {B : Matrix E E K} (h : a.Holds π ρ A B)
    (comm : ∀ T, Along π A T → Commute g.val T) : (a.after g).Holds π ρ A B := by
  obtain ⟨T,hT,he⟩ := h
  exact ⟨T,hT,he.trans (a.after_push g (comm T hT)).symm⟩

def ChartFrame.after (a : ChartFrame D E Ω) (g : (Matrix D D Ω)ˣ) :
    ChartFrame D E Ω := ⟨a.source,a.numeric.after g⟩

theorem ChartFrame.Holds.add_change {a : ChartFrame D E Ω} (g : (Matrix D D Ω)ˣ)
    {A : Channel.Op (D × D)} {B : Matrix (E × E) (E × E) K} (h : a.Holds π ρ A B)
    (comm : ∀ T, Along π (Controlled.conj (a.source.pair a.source).g A) T →
      Commute (g.val ⊗ₖ g.val) T) : (a.after g).Holds π ρ A B := by
  unfold Holds at *
  change ((a.numeric.after g).pair (a.numeric.after g)).Holds π ρ
    (Controlled.conj (a.source.pair a.source).g A) B
  rw [a.numeric.pair_after]
  exact BasisMap.Holds.add_commuting_change _ h comm

theorem ChartFrame.Holds.remove_change {a : ChartFrame D E Ω} (g : (Matrix D D Ω)ˣ)
    {A : Channel.Op (D × D)} {B : Matrix (E × E) (E × E) K} (h : (a.after g).Holds π ρ A B)
    (comm : ∀ T, Along π (Controlled.conj (a.source.pair a.source).g A) T →
      Commute (g.val ⊗ₖ g.val) T) : a.Holds π ρ A B :=
  BasisMap.Holds.remove_commuting_pair_change a.numeric g h comm

end Holant.Oracle.Chart.Transfer

namespace Holant.Pauli.Sites.Scan
open Matrix Channel Cook.Directed Oracle.Chart.Transfer Descent
open Channel.Filtration Channel.Filtration.ReplayOp
open scoped Classical Kronecker

variable {C D V E K Ω : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  [Nonempty D] [Fintype V] [Fintype E] [DecidableEq E] [Field K] [Field Ω]
  {G : Bundle C} {S : Set (Gate G D)} {I : V → Type}
  [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)] {N : Sites S I (fun _ => D)}
  {d : ℕ} {π : Place Ω} {ρ : K →+* Ω}
  {a : ChartFrame D E Ω} {p : Σ v,I v} {L : N.Numbered p} {q : Page d E K}
  (g : (Matrix D D Ω)ˣ)

abbrev GateCommutes : Prop :=
  ∀ s T, Along π (Controlled.conj (a.source.pair a.source).g (L.U.L.gate s)) T →
    Commute (g.val ⊗ₖ g.val) T

theorem FramedDepicts.after (h : FramedDepicts π ρ a L q)
    (comm : GateCommutes (π := π) (a := a) (L := L) g) :
    FramedDepicts π ρ (a.after g) L q :=
  ⟨h.count,h.copy.add_change g (comm ∅),fun j k e => (h.cell j k e).add_change g (comm {j})⟩

theorem FramedDepicts.before (h : FramedDepicts π ρ (a.after g) L q)
    (comm : GateCommutes (π := π) (a := a) (L := L) g) :
    FramedDepicts π ρ a L q :=
  ⟨h.count,h.copy.remove_change g (comm ∅),fun j k e => (h.cell j k e).remove_change g (comm {j})⟩

end Holant.Pauli.Sites.Scan
